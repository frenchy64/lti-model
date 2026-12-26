(ns lti-model.repl-test
  (:require [clojure.test :refer :all]
            [lti-model.repl :as repl]
            [lti-model.repl.run :as run]
            [lti-model.repl.help :as help])
  (:import [java.util.concurrent LinkedBlockingQueue]))

(deftest run-command-test
  (testing ":elab toggles elaboration display"
    (let [before @run/show-elab?]
      (try
        (is (re-find #"on" (with-out-str (repl/run-command! (LinkedBlockingQueue.) ":elab on"))))
        (is (true? @run/show-elab?))
        (is (re-find #"off" (with-out-str (repl/run-command! (LinkedBlockingQueue.) ":elab off"))))
        (is (false? @run/show-elab?))
        (finally (reset! run/show-elab? before)))))
  (testing "an unknown command says so"
    (is (re-find #"Unknown command :nope" (with-out-str (repl/run-command! (LinkedBlockingQueue.) ":nope")))))
  (testing ":types lists the built-in types"
    (is (re-find #"Int" (with-out-str (repl/run-command! (LinkedBlockingQueue.) ":types")))))
  (testing "the welcome text mentions the commands"
    (is (re-find #":help" help/welcome))))
