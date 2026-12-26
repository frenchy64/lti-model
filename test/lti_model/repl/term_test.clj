(ns lti-model.repl.term-test
  (:require [clojure.test :refer :all]
            [lti-model.repl.term :as term]))

(deftest visible-len-test
  (is (= 2 (term/visible-len (str term/esc "[31mab" term/esc "[0m"))))
  (is (= 3 (term/visible-len "abc"))))
