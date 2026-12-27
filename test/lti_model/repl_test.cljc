(ns lti-model.repl-test
  (:require [#?(:clj clojure.test :scittle lti-model.testing) :refer :all]
            [lti-model.repl.commands :as commands]
            [lti-model.repl.run :as run]
            [lti-model.repl.help :as help]))

(deftest run-command-test
  (testing ":elab toggles elaboration display"
    (let [before @run/show-elab?]
      (try
        (is (re-find #"on" (with-out-str (commands/run-command! ":elab on"))))
        (is (true? @run/show-elab?))
        (is (re-find #"off" (with-out-str (commands/run-command! ":elab off"))))
        (is (false? @run/show-elab?))
        (finally (reset! run/show-elab? before)))))
  (testing "an unknown command says so"
    (is (re-find #"Unknown command :nope" (with-out-str (commands/run-command! ":nope")))))
  (testing ":types lists the built-in types"
    (is (re-find #"Int" (with-out-str (commands/run-command! ":types")))))
  (testing "the welcome text mentions the commands"
    (is (re-find #":help" help/welcome))))
