(ns lti-model.repl
  "The interactive REPL for the external language, run under babashka (no JVM).

   Each submitted form is type checked, then evaluated. Results print below the
   form: \": Type\" then \"=> value\", or the error message on type errors.

   Keys:
     Enter           submit (or add a line, if the form is not finished yet)
     Ctrl-C          clear the line
     Ctrl-D          quit (on an empty line)
     Up / Down       history
     Alt-<letter>    insert a template form, the cursor lands on the `|` slot (see :shortcuts)

   Commands (typed alone on a line): :help :shortcuts :types :elab :step :reload :quit

   :reload quits; script/lti-repl then starts the REPL again straight away, so
   changes to the REPL's own code take effect.

   After a type error with a data flow, :step walks through the flows. Each step
   highlights in the source the subforms it concerns; Right/Enter/n go on, Left/p
   go back, q leaves.

   Start it with script/lti-repl from the repo root. (`bb lti-repl` alone exits
   with status 75 on :reload instead of restarting.)"
  (:require [clojure.string :as str]
            [lti-model.repl.help :as help]
            [lti-model.repl.history :as history]
            [lti-model.repl.input :as input]
            [lti-model.repl.keys :as keys]
            [lti-model.repl.run :as run]
            [lti-model.repl.step :as step]
            [lti-model.repl.commands :refer [run-command!]]
            [lti-model.repl.term :as term]))

(defn -main
  "Runs the REPL on the terminal until the user quits. Returns :reload if the user
   asked to restart it, else nil."
  [& _args]
  (let [q (keys/start-reader!)
        saved (term/enter-raw!)]
    (try
      (help/print-help!)
      (loop [history (history/load-history)]
        (let [text (input/read-input q history)]
          (cond
            (= text keys/eof-marker) nil

            (str/blank? text) (recur history)

            (= ":quit" (str/trim text)) nil

            (= ":reload" (str/trim text)) :reload

            :else
            (let [new? (not= text (peek history))]
              (when new? (history/save-history! text))
              (cond
                (= ":step" (str/trim text))
                (if-let [walk @run/last-walk]
                  (step/step-through! q walk)
                  (term/print-line! "No data flow to step through: the last form did not fail with a type error that has one."))

                (str/starts-with? text ":")
                (run-command! text)

                :else
                (run/eval-text! text))
              (recur (if new? (conj history text) history))))))
      (finally
        (term/restore! saved)))))
