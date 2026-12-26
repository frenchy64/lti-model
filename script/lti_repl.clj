;; Interactive REPL for the external language, run under babashka (no JVM).
;;
;;   script/lti-repl
;;
;; Each submitted form is type checked, then evaluated. Results print below the
;; form: ": Type" then "=> value", or the error message on type errors.
;;
;; Keys:
;;   Enter           submit (or add a line, if the form is not finished yet)
;;   Ctrl-C          clear the line; while a form is being checked or run, interrupt it
;;   Ctrl-D          quit (on an empty line)
;;   Up / Down       history
;;   Alt-<letter>    insert a template form, the cursor lands on the `|` slot (see :shortcuts)
;;
;; Commands (typed alone on a line): :help :shortcuts :types :quit
(ns lti-repl
  (:require [clojure.string :as str]
            [clojure.java.shell :refer [sh]]
            [clojure.pprint :refer [pprint]]
            [lti-model.core :as lti]
            [lti-model.errors :as errors]
            [lti-model.util :as u])
  (:import [java.util.concurrent LinkedBlockingQueue TimeUnit]
           [java.io PushbackReader StringReader StringWriter]))

;; ---------------------------------------------------------------------------
;; Terminal handling

(def esc (str (char 27)))
(def reset-color (str esc "[0m"))
(def colors {:red "[31m" :green "[32m" :yellow "[33m" :cyan "[36m" :bold "[1m" :dim "[2m"})

(defn stty [args]
  (sh "sh" "-c" (str "stty " args " < /dev/tty")))

(defn enter-raw!
  "Puts the terminal in a mode where keys arrive one at a time and Ctrl-C is
   delivered as a byte rather than a signal. Returns the saved settings, or nil
   when stdin is not a terminal (then input is just read as a pipe)."
  []
  (let [{:keys [exit out]} (sh "sh" "-c" "stty -g < /dev/tty")]
    (when (zero? exit)
      (stty "-icanon -echo -isig min 1 time 0")
      (str/trim out))))

(defn restore! [saved]
  (when saved
    (sh "sh" "-c" (str "stty " saved " < /dev/tty"))))

(defn tty-cols
  "Terminal width. Falls back to 80 when unknown (no tty, or a pty with no size)."
  []
  (let [{:keys [exit out]} (sh "sh" "-c" "stty size < /dev/tty")
        cols (when (zero? exit)
               (some-> (str/split (str/trim out) #"\s+") second parse-long))]
    (if (and cols (pos? cols)) cols 80)))

;; ---------------------------------------------------------------------------
;; Keys. A reader thread moves bytes from stdin into a queue, so the main
;; thread can watch for Ctrl-C while a form is being checked or evaluated.

(def eof-marker ::eof)

(defn start-reader! ^LinkedBlockingQueue []
  (let [q (LinkedBlockingQueue.)
        in System/in]
    (doto (Thread. (fn []
                     (loop []
                       (let [b (.read in)]
                         (if (neg? b)
                           (.put q eof-marker)
                           (do (.put q b) (recur)))))))
      (.setDaemon true)
      (.start))
    q))

;; Bytes read while a form is running (other than Ctrl-C) wait here, in order,
;; for the next prompt. Only the main thread consumes them.
(def pending (atom clojure.lang.PersistentQueue/EMPTY))

(defn take-raw
  "Next byte, blocking. Pending bytes come first."
  [^LinkedBlockingQueue q]
  (let [p @pending]
    (if (seq p)
      (do (reset! pending (pop p)) (peek p))
      (.take q))))

(defn poll-ms [^LinkedBlockingQueue q ms]
  (let [p @pending]
    (if (seq p)
      (do (reset! pending (pop p)) (peek p))
      (.poll q ms TimeUnit/MILLISECONDS))))

(defn read-utf8 [^LinkedBlockingQueue q b]
  (if (< b 0x80)
    (str (char b))
    (let [n (cond (< b 0xE0) 2 (< b 0xF0) 3 :else 4)
          more (take-while number? (take (dec n) (repeatedly #(poll-ms q 30))))]
      (String. (byte-array (map unchecked-byte (cons b more))) "UTF-8"))))

(defn csi-token [params final]
  (case final
    \A [:up] \B [:down] \C [:right] \D [:left] \H [:home] \F [:end]
    \~ (case params
         "1" [:home] "7" [:home] "4" [:end] "8" [:end] "3" [:delete]
         [:ignore])
    [:ignore]))

(defn read-csi [^LinkedBlockingQueue q]
  (loop [params ""]
    (let [b (poll-ms q 30)]
      (cond
        (or (nil? b) (= b eof-marker)) [:ignore]
        (<= 0x40 b 0x7e) (csi-token params (char b))
        :else (recur (str params (char b)))))))

(defn read-key
  "Blocks for the next key and returns a token such as [:char \"a\"], [:enter],
   [:alt \\a], [:ctrl-c] or [:eof]."
  [^LinkedBlockingQueue q]
  (let [b (take-raw q)]
    (cond
      (= b eof-marker) [:eof]
      (= b 27) (let [b2 (poll-ms q 30)]
                 (cond
                   (nil? b2) [:ignore]
                   (= b2 eof-marker) [:eof]
                   (#{91 79} b2) (read-csi q)      ; ESC [ or ESC O
                   :else [:alt (char b2)]))
      (#{10 13} b) [:enter]
      (#{8 127} b) [:backspace]
      (= b 3) [:ctrl-c]
      (= b 4) [:ctrl-d]
      (= b 1) [:home]
      (= b 5) [:end]
      (= b 21) [:kill-to-start]
      (= b 2) [:left]                 ; C-b
      (= b 6) [:right]                ; C-f
      (= b 23) [:kill-word-back]      ; C-w
      (= b 16) [:up]                  ; C-p
      (= b 14) [:down]                ; C-n
      (< b 32) [:ignore]
      :else [:char (read-utf8 q b)])))

;; ---------------------------------------------------------------------------
;; Line editor state: {:buf String, :cur Int (index into buf), :up Int (rows the
;; cursor sits below the top of the block), :cols Int}

(def prompt "lti> ")
(def cont-prompt "...> ")

(defn layout
  "Splits buf into terminal rows, wrapping at cols. Returns the rows and the
   row/column where the cursor sits."
  [buf cur cols]
  (let [before (subs buf 0 cur)
        cur-line (count (filter #{\newline} before))
        cur-col (count (if-let [i (str/last-index-of before "\n")]
                         (subs before (inc i))
                         before))
        lines (str/split buf #"\n" -1)
        pre #(if (zero? %) prompt cont-prompt)
        chunked (for [[i l] (map-indexed vector lines)]
                  (let [full (str (pre i) l)]
                    {:rows (mapv #(apply str %) (partition-all cols full))
                     :cur-row (when (= i cur-line)
                                (quot (+ (count (pre i)) cur-col) cols))
                     :cur-col (when (= i cur-line)
                                (rem (+ (count (pre i)) cur-col) cols))}))
        rows-before (reductions + 0 (map #(count (:rows %)) chunked))
        cur-entry (nth chunked cur-line)
        offset (nth rows-before cur-line)]
    {:rows (vec (mapcat :rows chunked))
     :crow (+ offset (:cur-row cur-entry))
     :ccol (:cur-col cur-entry)}))

(defn render! [st]
  (let [{:keys [buf cur up cols]} @st
        {:keys [rows crow ccol]} (layout buf cur cols)]
    (print (str "\r" (when (pos? up) (str esc "[" up "A")) esc "[J"))
    (print (str/join "\r\n" rows))
    (let [back-up (- (dec (count rows)) crow)]
      (when (pos? back-up) (print (str esc "[" back-up "A"))))
    (print (str "\r" (when (pos? ccol) (str esc "[" ccol "C"))))
    (flush)
    (swap! st assoc :up crow)))

(defn insert [{:keys [buf cur] :as st} s]
  (assoc st
         :buf (str (subs buf 0 cur) s (subs buf cur))
         :cur (+ cur (count s))))

(defn backspace [{:keys [buf cur] :as st}]
  (if (zero? cur)
    st
    (assoc st :buf (str (subs buf 0 (dec cur)) (subs buf cur)) :cur (dec cur))))

(defn- word-char? [c]
  (Character/isLetterOrDigit (char c)))

(defn kill-word-back
  "Deletes backward to the start of the previous word, as Emacs does: skip
   non-word characters, then the word itself. A word is a run of letters and digits."
  [{:keys [buf cur] :as st}]
  (let [start (loop [i cur]
                (cond
                  (zero? i) 0
                  (word-char? (nth buf (dec i))) (loop [j i]
                                                   (if (and (pos? j) (word-char? (nth buf (dec j))))
                                                     (recur (dec j))
                                                     j))
                  :else (recur (dec i))))]
    (assoc st :buf (str (subs buf 0 start) (subs buf cur)) :cur start)))

(defn delete-at [{:keys [buf cur] :as st}]
  (if (>= cur (count buf))
    st
    (assoc st :buf (str (subs buf 0 cur) (subs buf (inc cur))))))

(defn read-forms [text]
  (with-open [rdr (PushbackReader. (StringReader. text))]
    (loop [acc []]
      (let [f (read {:eof eof-marker} rdr)]
        (if (= f eof-marker)
          acc
          (recur (conj acc f)))))))

(defn complete?
  "True unless the text ends inside an unfinished form (unclosed bracket or string)."
  [text]
  (try
    (read-forms text)
    true
    (catch Exception e
      (not (re-find #"EOF" (str (ex-message e)))))))

;; ---------------------------------------------------------------------------
;; Shortcuts. Alt-<letter> inserts a template; `|` marks where the cursor goes.

(def shortcuts
  [[\a "app"    "(app |inc 1)"                     "apply a function to an argument"]
   [\f "fn"     "(fn [|x] x)"                      "anonymous function (type inferred from use)"]
   [\i "ann"    "(ann |(fn [x] x) [Int :-> Int])"  "annotate a form with a type"]
   [\l "let"    "(let [|x 1] x)"                   "local binding"]
   [\m "map"    "(map |inc [1 2 3])"               "map a function over a sequence"]
   [\r "reduce" "(reduce |+ 0 [1 2 3])"            "fold a sequence"]
   [\c "comp"   "(comp |inc inc)"                  "compose functions"]
   [\p "partial" "(partial |+ 1)"                  "partially apply a function"]
   [\d "app2"   "(app2 |+ 1 2)"                    "apply a two-argument function"]
   [\v "vector" "[|1 2 3]"                         "sequence literal"]])

(def shortcut-by-key
  (into {} (map (fn [[k _ template _]] [k template])) shortcuts))

(defn insert-template [{:keys [buf cur] :as st} template]
  (let [i (str/index-of template "|")
        text (str/replace template "|" "")]
    (assoc st
           :buf (str (subs buf 0 cur) text (subs buf cur))
           :cur (+ cur i))))

;; ---------------------------------------------------------------------------
;; Type checking and evaluation

(def type-opts lti/default-opts)

(defn check-and-eval
  "Type checks and then evaluates one form. Returns {:type :value} or throws."
  [form]
  (let [r (binding [*out* (StringWriter.)] ; the checker has stray debug prints
            (lti/check-form (lti/parse-type '? type-opts) {} form type-opts))
        t (lti/unparse-type (u/ret-t r) type-opts)
        v (lti/eval-form form)]
    {:type (pr-str t) :elab (u/ret-e r) :value v}))

(defn run-interruptibly
  "Runs check-and-eval on its own thread, so Ctrl-C (byte 3 on q) can interrupt
   it. Returns {:type :value}, {:error msg}, or {:interrupted true}."
  [^LinkedBlockingQueue q form]
  (let [result (promise)
        worker (Thread.
                 (fn []
                   (deliver result
                            (try
                              (try
                                (check-and-eval form)
                                (catch InterruptedException e
                                  (throw e))
                                (catch Throwable e
                                  {:error (if (u/type-error? e)
                                            ; formatting can be interrupted too
                                            (errors/format-type-error form e)
                                            (or (ex-message e) (str e)))}))
                              (catch InterruptedException _
                                {:interrupted true})))))]
    (.setDaemon worker true)
    (.start worker)
    (loop []
      (if (realized? result)
        @result
        (let [k (.poll q 50 TimeUnit/MILLISECONDS)]
          (cond
            (nil? k) nil
            (= k 3) (.interrupt worker)
            :else (swap! pending conj k))
          (recur))))))

(def show-elab? (atom false))

(defn show-result! [{:keys [type elab value error interrupted]}]
  (cond
    interrupted (println (str esc (colors :yellow) "Interrupted." reset-color))
    error (doseq [l (str/split-lines error)]
            (println (str esc (colors :red) "  " l reset-color)))
    :else (do (println (str esc (colors :cyan) "  : " type reset-color))
              (when @show-elab?
                (doseq [l (str/split-lines (str/trimr (with-out-str (pprint elab))))]
                  (println (str esc (colors :dim) "  elab: " l reset-color))))
              (println (str esc (colors :green) "  => "
                            (if (and (ifn? value) (not (coll? value)))
                              "#<function>"
                              (pr-str value))
                            reset-color))))
  (flush))

(defn eval-text!
  "Evaluates each form in text, stopping at the first error or interrupt."
  [q text]
  (try
    (loop [forms (read-forms text)]
      (when-let [f (first forms)]
        (let [r (run-interruptibly q f)]
          (show-result! r)
          (when-not (or (:error r) (:interrupted r))
            (recur (rest forms))))))
    (catch Exception e
      (show-result! {:error (or (ex-message e) (str e))}))))

;; ---------------------------------------------------------------------------
;; Help text

(def welcome
  (str/join
    "\n"
    ["lti-model: a typed Clojure-like language. Every form is type checked before",
     "it runs. Results print below the form: \": Type\" then \"=> value\". Type",
     "errors print below the form too, and explain what was expected.",
     "",
     "  (inc 1)                          => 2",
     "  (app inc 1)                      apply a function value to an argument",
     "  (map inc [1 2 3])                sequences are vectors; map, reduce, mapT, intoT",
     "  (fn [x] (inc x))                 anonymous function; its type comes from its use",
     "  (ann (fn [x] x) [Int :-> Int])   annotate a form with a type",
     "  (let [x 1] (+ x x))              local bindings",
     "  (comp inc inc)                   composition, partial, id, app0, app2, every-pred",
     "",
     "Types: Int, Num, Str, Any, Nothing, (Seq T), [A B :-> R] functions, (IFn ...),",
     "(U A B) unions, (I A B) intersections, (All [a] T) polymorphism, (Rec [a] T)",
     "recursion. In an (ann e T), ? means \"infer this part\".",
     "",
     "Commands: :help  :shortcuts  :types  :elab [on|off]  :quit",
     "Ctrl-C interrupts type checking or evaluation. Ctrl-D quits on an empty line.",
     "Up/Down recall earlier forms. Enter adds a line while a form is unfinished."]))

(defn shortcuts-text []
  (str/join
    "\n"
    (cons "Alt-<key> inserts a template; the cursor lands on the | slot:"
          (for [[k name template desc] shortcuts]
            (format "  Alt-%s  %-8s %-34s %s" k name (str/replace template "|" "") desc)))))

(defn types-text []
  (str/join
    "\n"
    (for [[sym t] (sort-by key lti/constant-type)]
      (format "  %-10s : %s" sym (pr-str (lti/unparse-type t type-opts))))))

;; ---------------------------------------------------------------------------
;; Input loop

(defn print-line! [s]
  (println s)
  (flush))

(defn finish-line!
  "Moves the cursor to the end of the input block and starts a fresh line."
  [st]
  (swap! st assoc :cur (count (:buf @st)))
  (render! st)
  (print "\r\n")
  (flush))

(defn read-input
  "Reads one submission (possibly several lines). Returns the text, or ::eof."
  [q history]
  (let [st (atom {:buf "" :cur 0 :up 0 :cols (tty-cols)})]
    (render! st)
    (loop [hpos nil saved ""]
      (let [[kind arg] (read-key q)
            {:keys [buf cur]} @st]
        (case kind
          :eof (do (print "\r\n") (flush) ::eof)

          :char (do (swap! st insert arg) (render! st) (recur nil saved))
          :backspace (do (swap! st backspace) (render! st) (recur nil saved))
          :delete (do (swap! st delete-at) (render! st) (recur nil saved))

          :ctrl-d (if (str/blank? buf)
                    (do (print "\r\n") (flush) ::eof)
                    (do (swap! st delete-at) (render! st) (recur nil saved)))

          :enter
          (cond
            (or (str/blank? buf) (str/starts-with? buf ":") (complete? buf))
            (do (finish-line! st) buf)

            :else
            (do (swap! st insert "\n") (render! st) (recur nil saved)))

          :ctrl-c
          (do (if (str/blank? buf)
                (do (finish-line! st)
                    (print-line! "(Ctrl-D or :quit to leave)"))
                (finish-line! st))
              (reset! st {:buf "" :cur 0 :up 0 :cols (tty-cols)})
              (render! st)
              (recur nil saved))

          :left (do (swap! st assoc :cur (max 0 (dec cur))) (render! st) (recur hpos saved))
          :right (do (swap! st assoc :cur (min (count buf) (inc cur))) (render! st) (recur hpos saved))
          :home (do (swap! st assoc :cur 0) (render! st) (recur hpos saved))
          :end (do (swap! st assoc :cur (count buf)) (render! st) (recur hpos saved))

          :kill-word-back (do (swap! st kill-word-back) (render! st) (recur nil saved))

          :kill-to-start (do (swap! st (fn [s] (assoc s :buf (subs buf cur) :cur 0)))
                             (render! st) (recur nil saved))

          :up (if (empty? history)
                (recur hpos saved)
                (let [np (if hpos (max 0 (dec hpos)) (dec (count history)))]
                  (swap! st #(assoc % :buf (history np) :cur (count (history np))))
                  (render! st)
                  (recur np (if hpos saved buf))))

          :down (cond
                  (nil? hpos) (recur hpos saved)
                  (>= (inc hpos) (count history)) (do (swap! st #(assoc % :buf saved :cur (count saved)))
                                                      (render! st) (recur nil saved))
                  :else (let [np (inc hpos)]
                          (swap! st #(assoc % :buf (history np) :cur (count (history np))))
                          (render! st) (recur np saved)))

          :alt (if-let [template (shortcut-by-key arg)]
                 (do (swap! st insert-template template) (render! st) (recur nil saved))
                 (recur hpos saved))

          ;; :ignore and anything unrecognised
          (recur hpos saved))))))

(defn print-help! []
  (print-line! welcome))

(defn elab-status [] (str "Elaboration display " (if @show-elab? "on" "off") "."))

(defn run-command! [cmd]
  (let [[name arg] (str/split (str/trim cmd) #"\s+" 2)]
    (case name
      (":help" ":h") (print-help!)
      ":shortcuts" (print-line! (shortcuts-text))
      ":types" (print-line! (types-text))
      ":elab" (do (case arg
                    nil (swap! show-elab? not)
                    "on" (reset! show-elab? true)
                    "off" (reset! show-elab? false)
                    (print-line! "Usage: :elab [on|off]"))
                  (print-line! (elab-status)))
      (print-line! (str "Unknown command " cmd ". Try :help.")))
    :continue))

(defn -main []
  (let [q (start-reader!)
        saved (enter-raw!)]
    (try
      (print-help!)
      (loop [history []]
        (let [text (read-input q history)]
          (cond
            (= text eof-marker) nil

            (str/blank? text) (recur history)

            (= ":quit" (str/trim text)) nil

            :else
            (do
              (if (str/starts-with? text ":")
                (run-command! text)
                (eval-text! q text))
              (recur (if (= text (peek (vec history)))
                       history
                       (conj history text)))))))
      (finally
        (restore! saved)))))

(-main)
