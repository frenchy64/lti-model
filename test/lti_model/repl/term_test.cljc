(ns lti-model.repl.term-test
  (:require [#?(:clj clojure.test :scittle lti-model.testing) :refer :all]
            [lti-model.repl.term :as term]))

;; The escape character is written out, not taken from term/esc, which is empty in Scittle.
(deftest visible-len-test
  (is (= 2 (term/visible-len "\u001b[31mab\u001b[0m")))
  (is (= 3 (term/visible-len "abc"))))
