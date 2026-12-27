(ns lti-model.repl.forms-test
  (:require [#?(:clj clojure.test :scittle lti-model.testing) :refer :all]
            [lti-model.repl.forms :as forms]))

(deftest read-forms-test
  (is (= '[(inc 1) 2] (forms/read-forms "(inc 1) 2")))
  (is (= [] (forms/read-forms "   "))))

(deftest complete?-test
  (is (true? (forms/complete? "(inc 1)")))
  (is (true? (forms/complete? ":help")))
  (is (true? (forms/complete? "")))
  (testing "an unfinished form asks for more input"
    (is (false? (forms/complete? "(inc 1")))
    (is (false? (forms/complete? "\"abc")))
    (is (false? (forms/complete? "[1 (2"))))
  (testing "a stray closing bracket is an error, not a reason to wait"
    (is (true? (forms/complete? "1)")))))
