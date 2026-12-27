(ns lti-model.repl.run-test
  (:require [#?(:clj clojure.test :scittle lti-model.testing) :refer :all]
            [lti-model.repl.run :as run]))

(deftest check-and-eval-test
  (let [r (run/check-and-eval '(inc 1) run/type-opts)]
    (is (= "Int" (:type r)))
    (is (= 2 (:value r)))))

(deftest run-form-test
  (testing "a well-typed form gives its type and value"
    (is (= 2 (:value (run/run-form '(inc 1))))))
  (testing "a type error comes back as a message, not an exception"
    (let [r (run/run-form '(inc "x"))]
      (is (string? (:error r)))
      (is (not (contains? r :value))))))

(deftest show-result-test
  (testing "a value and its type are printed"
    (let [out (with-out-str (run/show-result! {:type "Int" :value 2}))]
      (is (re-find #"Int" out))
      (is (re-find #"=> 2" out))))
  (testing "an error prints its message"
    (is (re-find #"boom" (with-out-str (run/show-result! {:error "boom"}))))))
