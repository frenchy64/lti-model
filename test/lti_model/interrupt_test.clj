(ns lti-model.interrupt-test
  (:require [clojure.test :refer :all]
            [lti-model.core :as lti]
            [lti-model.external-eval :as ext]
            [lti-model.util :as u]))

(deftest check-interrupt-test
  (testing "check-interrupt! does nothing when the thread is not interrupted"
    (is (nil? (u/check-interrupt!))))
  (testing "check-interrupt! throws once the thread is interrupted"
    (try
      (.interrupt (Thread/currentThread))
      (is (thrown? InterruptedException (u/check-interrupt!)))
      (finally (Thread/interrupted)))))

(deftest checker-interrupt-test
  (testing "a check throws InterruptedException when its thread is interrupted"
    (try
      (.interrupt (Thread/currentThread))
      (is (thrown? InterruptedException
                   (lti/check-form (lti/parse-type '? lti/default-opts) {} '(inc 1) lti/default-opts)))
      (finally (Thread/interrupted))))
  (testing "without an interrupt the same check succeeds"
    (is (some? (lti/check-form (lti/parse-type '? lti/default-opts) {} '(inc 1) lti/default-opts)))))

(deftest evaluator-interrupt-test
  (testing "an evaluation op throws InterruptedException when its thread is interrupted"
    (try
      (.interrupt (Thread/currentThread))
      (is (thrown? InterruptedException (ext/app inc 1)))
      (finally (Thread/interrupted))))
  (testing "without an interrupt the op succeeds"
    (is (= 2 (ext/app inc 1)))))
