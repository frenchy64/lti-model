(ns lti-repl-app
  "The browser front end of lti-model's REPL. The language and the REPL logic
   are the same .cljc files the terminal REPL uses (see src/lti_model/repl/);
   this namespace only handles the page: the log of submissions and the input box."
  (:require [clojure.string :as str]
            [lti-model.repl.commands :as cmd]
            [lti-model.repl.forms :as forms]
            [lti-model.repl.help :as help]
            [lti-model.repl.run :as run]))

(defn evaluate
  "Runs one submission the way the terminal REPL does. Returns the printed output."
  [text]
  (let [t (str/trim text)]
    (cond
      (= ":reload" t) (do (js/location.reload) "")
      (= ":quit" t) "Quitting is not available in the browser: close the tab instead.\n"
      (str/starts-with? t ":") (with-out-str (cmd/run-command! t))
      :else (with-out-str (run/eval-text! text)))))

(defn- by-id [id] (js/document.getElementById id))

(defn- add-entry! [log src out]
  (let [entry (js/document.createElement "div")
        src-el (js/document.createElement "pre")
        out-el (js/document.createElement "pre")]
    (set! (.-className entry) "entry")
    (set! (.-className src-el) "src")
    (set! (.-className out-el) "out")
    (set! (.-textContent src-el) src)
    (set! (.-textContent out-el) out)
    (.appendChild entry src-el)
    (.appendChild entry out-el)
    (.appendChild log entry)
    (set! (.-scrollTop log) (.-scrollHeight log))))

(defn- submit! [input log history]
  (let [text (.-value input)]
    (when-not (str/blank? text)
      (swap! history conj text)
      (add-entry! log text (evaluate text))
      (set! (.-value input) ""))))

(defn- recall!
  "Moves through the history (Up when delta is -1, Down when it is 1). The
   position is nil when not recalling."
  [input history pos delta]
  (let [hs @history
        idx (if (nil? @pos) (count hs) @pos)
        new-idx (+ idx delta)]
    (cond
      (neg? new-idx) nil
      (>= new-idx (count hs)) (do (reset! pos nil)
                                  (set! (.-value input) ""))
      :else (do (reset! pos new-idx)
                (set! (.-value input) (nth hs new-idx))))))

(defn- on-keydown
  "Enter submits a finished form (otherwise it adds a line, as in the terminal
   REPL). Shift-Enter always adds a line. Up/Down recall earlier submissions
   when the input is a single line."
  [input log history pos e]
  (let [single-line? (not (str/includes? (.-value input) "\n"))]
    (case (.-key e)
      "Enter" (when-not (.-shiftKey e)
                (when (forms/complete? (.-value input))
                  (.preventDefault e)
                  (reset! pos nil)
                  (submit! input log history)))
      "ArrowUp" (when (and single-line? (seq @history))
                  (.preventDefault e)
                  (recall! input history pos -1))
      "ArrowDown" (when (and single-line? @pos)
                    (.preventDefault e)
                    (recall! input history pos 1))
      nil)))

(defn start! []
  (when-let [input (by-id "input")]
    (let [log (by-id "log")
          history (atom [])
          pos (atom nil)]
      (add-entry! log "" (with-out-str (help/print-help!)))
      (.addEventListener input "keydown" (fn [e] (on-keydown input log history pos e)))
      (.focus input))))

(start!)
