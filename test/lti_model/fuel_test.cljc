(ns lti-model.fuel-test
  (:require [#?(:clj clojure.test :scittle lti-model.testing) :refer :all]
            [lti-model.core :as lti]
            [lti-model.repl.run :as run]
            [lti-model.util :as u]))

(deftest check-interrupt-fuel-test
  (testing "each check uses one unit of fuel, and the check after the last unit runs out"
    (let [opts {:lti-model/fuel (atom 2)}]
      (u/check-interrupt! opts)
      (u/check-interrupt! opts)
      (is (thrown? #?(:clj Exception :scittle :default) (u/check-interrupt! opts)))
      (is (true? (u/out-of-fuel? (try (u/check-interrupt! opts) nil
                                       (catch #?(:clj Exception :scittle :default) e e)))))))
  (testing "no fuel key means no limit"
    (dotimes [_ 1000] (u/check-interrupt! {}))
    (is true)))

(deftest check-type-fuel-test
  (testing "a form that checks within its fuel has its type"
    (is (= {:type "Int"} (run/check-type '(inc 1) 100))))
  (testing "running out of fuel is reported as such"
    (let [r (run/check-type '(inc 1) 0)]
      (is (true? (:out-of-fuel r)))
      (is (string? (:error r))))))
