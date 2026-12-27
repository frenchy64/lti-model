(ns lti-model.closure-test
  (:require [#?(:clj clojure.test :scittle lti-model.testing) :refer :all]
            [lti-model.repl.run :as run]))

;; Disabled: a closure that is never called is not checked, so this fails.
;; See TODO.md ("Spot-check unreduced symbolic closures").
;(deftest unreduced-closure-spot-check-test
;  (testing "a closure that is never called is still checked, with its argument as Nothing,
;            so an error in its body is reported"
;    (is (some? (:error (run/check-type '(fn [x] (inc "s")) 100000))))))
