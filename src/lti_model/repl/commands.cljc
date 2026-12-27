(ns lti-model.repl.commands
  "The colon commands (:help, :types, :elab, ...), shared by the terminal REPL and
   the browser REPL. :reload and :quit are handled by each front end."
  (:require [clojure.string :as str]
            [lti-model.repl.help :as help]
            [lti-model.repl.run :as run]
            [lti-model.repl.shortcuts :as sc]
            [lti-model.repl.term :as term]))

(defn- elab-status [] (str "Elaboration display " (if @run/show-elab? "on" "off") "."))

(defn run-command!
  "Runs a command line such as \":types\". Returns :continue."
  [cmd]
  (let [[name arg] (str/split (str/trim cmd) #"\s+" 2)]
    (case name
      (":help" ":h") (help/print-help!)
      ":shortcuts" (term/print-line! (sc/shortcuts-text))
      ":types" (term/print-line! (help/types-text))
      ":elab" (do (case arg
                    nil (swap! run/show-elab? not)
                    "on" (reset! run/show-elab? true)
                    "off" (reset! run/show-elab? false)
                    (term/print-line! "Usage: :elab [on|off]"))
                  (term/print-line! (elab-status)))
      (term/print-line! (str "Unknown command " cmd ". Try :help.")))
    :continue))
