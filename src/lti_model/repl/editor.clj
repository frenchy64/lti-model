(ns lti-model.repl.editor
  "The line editor: a buffer of text with a cursor, drawn on the terminal as
   wrapped rows. The functions that change the buffer are pure, taking and
   returning the state map {:buf String, :cur Int, :up Int, :cols Int}; `render!`
   and `finish-line!` draw it."
  (:require [clojure.string :as str]
            [lti-model.repl.term :as term]))

(def prompt "lti> ")
(def cont-prompt "...> ")

(defn new-state
  "An empty editor state for a terminal cols wide."
  [cols]
  {:buf "" :cur 0 :up 0 :cols cols})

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
        {:keys [rows crow ccol]} (layout buf cur cols)
        esc term/esc]
    (print (str "\r" (when (pos? up) (str esc "[" up "A")) esc "[J"))
    (print (str/join "\r\n" rows))
    (let [back-up (- (dec (count rows)) crow)]
      (when (pos? back-up) (print (str esc "[" back-up "A"))))
    (print (str "\r" (when (pos? ccol) (str esc "[" ccol "C"))))
    (flush)
    (swap! st assoc :up crow)))

(defn finish-line!
  "Moves the cursor to the end of the input block and starts a fresh line."
  [st]
  (swap! st assoc :cur (count (:buf @st)))
  (render! st)
  (print "\r\n")
  (flush))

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

(defn insert-template
  "Inserts template at the cursor, leaving the cursor at its `|` marker."
  [{:keys [buf cur] :as st} template]
  (let [i (str/index-of template "|")
        text (str/replace template "|" "")]
    (assoc st
           :buf (str (subs buf 0 cur) text (subs buf cur))
           :cur (+ cur i))))
