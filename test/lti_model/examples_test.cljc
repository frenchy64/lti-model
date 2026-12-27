(ns lti-model.examples-test
  (:require [#?(:clj clojure.test :scittle lti-model.testing) :refer :all]
            [lti-model.examples :as ex]
            [lti-model.repl.run :as run]))

;; Each example's claims hold: whether it type checks, whether it runs out of fuel (diverges?),
;; and that its :fuel is enough. An entry whose :fuel is the string "100+" needs more than 100,
;; so its claims are checked with a larger budget instead.
(def ^:private big-budget 100000)

(deftest examples-test
  (doseq [{:keys [name expr type-checks? diverges? fuel]} ex/examples]
    (testing name
      (let [budget (if (number? fuel) fuel big-budget)
            r (run/check-type expr budget)]
        (is (= type-checks? (not (:error r))) "type-checks?")
        (is (not (:out-of-fuel r)) "the checker settles within the budget")
        (when type-checks?
          (is (not (:out-of-fuel (run/run-with-fuel expr budget))) "checking and running fit the budget")
          (is (= diverges? (boolean (:out-of-fuel (run/run-with-fuel expr budget))))
              "diverges?: runs out of fuel"))))))
