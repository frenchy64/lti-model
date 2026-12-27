(ns lti-model.repl.step
  "Steps through the data flow of a type error one step at a time, on the terminal."
  (:require [lti-model.errors :as errors]
            [lti-model.repl.keys :as keys]
            [lti-model.repl.term :as term :refer [esc colors reset-color]]))

(defn render-segments
  "The segments from errors/segments as text, the marked ones in reverse video."
  [segs]
  (apply str (for [{:keys [text marked?]} segs]
               (if marked? (str esc "[7m" text esc "[27m") text))))

(defn- step-lines
  "The lines drawn for step i of walk w, at nesting depth. Also returns :into,
   the nested walk an i key enters (if any), and :total, the number of steps."
  [w i depth]
  (let [{:keys [index shapes source flows] total :count} (errors/step-frame w i)
        into (:into (nth (:steps w) i))]
    {:into into
     :total total
     :lines (concat
              [(str esc (colors :bold) "Data flow step " (inc index) " of " total reset-color
                    (when (pos? depth) (str " (nested " depth " deep)"))
                    esc (colors :dim)
                    (str "  (right/enter next, left back, "
                         (when into "i into nested, ")
                         (when (pos? depth) "backspace out, ")
                         "q quit)")
                    reset-color)]
              [(str "  " (render-segments source))]
              (for [{:keys [title segments]} shapes]
                (str "  " title ": " (render-segments segments)))
              (for [{:keys [current? text]} flows]
                (if current?
                  (str esc (colors :yellow) "> " text reset-color)
                  (str "  " text))))}))

(defn- movement
  "How a key moves through the steps: +1, -1, or nil when it does not move."
  [kind arg]
  (cond
    (#{:right :enter :down} kind) 1
    (and (= kind :char) (#{"n" " " "j"} arg)) 1
    (#{:left :up} kind) -1
    (and (= kind :char) (#{"p" "k"} arg)) -1))

(defn step-through!
  "Shows the data flow of a type error one step at a time. The source
   shows in reverse video the parts the current step concerns, the current flow
   is marked in the list of flows, and the expected type is shown above them.
   A step with a nested walk (its value has a data flow of its own) can be entered
   with i and left with Backspace. Right/Enter/n/Space go on, Left/p go back,
   q or Ctrl-C leave."
  [q walk]
  (let [cols (term/tty-cols)]
    ;; stack: the walk being shown on top, with the index of its current step
    (loop [stack [{:walk walk :i 0}] drawn 0]
      (when (pos? drawn)
        (print (str esc "[" drawn "A\r" esc "[J")))
      (let [{w :walk i :i} (peek stack)
            depth (dec (count stack))
            {:keys [into total lines]} (step-lines w i depth)
            rows (reduce + (for [l lines]
                             (max 1 (quot (+ (term/visible-len l) cols -1) cols))))]
        (doseq [l lines] (print (str l "\r\n")))
        (flush)
        (let [[kind arg] (keys/read-key q)
              move (movement kind arg)
              quit? (or (#{:ctrl-c :ctrl-d :eof} kind) (and (= kind :char) (= arg "q")))]
          (cond
            quit? (do (print (str esc "[" rows "A\r" esc "[J")) (flush))
            move (recur (conj (pop stack)
                              (assoc (peek stack) :i (max 0 (min (dec total) (+ i move)))))
                        rows)
            (and into (= kind :char) (= arg "i"))
            (recur (conj stack {:walk into :i 0}) rows)
            (and (pos? depth) (= kind :backspace))
            (recur (pop stack) rows)
            :else (recur stack rows)))))))
