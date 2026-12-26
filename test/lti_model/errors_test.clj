(ns lti-model.errors-test
  (:require [clojure.test :refer :all]
            [clojure.string :as str]
            [lti-model.core :as lti]
            [lti-model.errors :as errors]
            [lti-model.flow :as flow]
            [lti-model.util :as u]))

; The type error thrown by checking `e` against prototype `P`, or nil if it checks.
(defn- type-err [P e]
  (try
    (lti/check-form (lti/parse-type P lti/default-opts) {} e lti/default-opts)
    nil
    (catch clojure.lang.ExceptionInfo ex
      (when (u/type-error? ex) ex))))

(defn- error-report [P e]
  (let [ex (type-err P e)]
    (assert ex (str "expected a type error for " (pr-str e)))
    (errors/format-type-error e ex)))

(defn- caret-line
  "The line of the report that holds the carets, or nil."
  [s]
  (first (filter #(str/includes? % "^") (str/split-lines s))))

(deftest type-error-predicate-test
  (is (u/type-error? (type-err '? '(inc "a"))))
  (is (not (u/type-error? (ex-info "plain" {}))))
  (is (not (u/type-error? (Exception. "not ex-info")))))

(deftest error-data-test
  (let [ex (type-err '? '(inc "a"))
        data (ex-data ex)]
    (testing "innermost failing form is recorded"
      (is (= '(inc "a") (::u/loc data))))
    (testing "function and argument types are recorded"
      (is (= '[Int :-> Int] (::u/function data)))
      (is (= [["a" 'Str]] (::u/arguments data))))
    (testing "expected wildcard is recorded as ?"
      (is (= "?" (str (::u/expected data))))))
  (let [ex (type-err '[Int :-> Int] '(ann (fn [x] x) [Str :-> Int]))
        data (ex-data ex)]
    (testing "mismatch records actual and expected types"
      (is (= "Str" (str (::u/actual data))))
      (is (= "Int" (str (::u/expected data)))))
    (testing "the innermost form is the one that failed"
      (is (= 'x (::u/loc data))))))

(deftest report-headline-test
  (testing "application failure"
    (is (str/starts-with?
          (error-report '? '(inc "a"))
          "Could not apply a function of type [Int :-> Int] to these arguments.")))
  (testing "mismatch"
    (is (str/starts-with?
          (error-report '[Int :-> Int] '(ann (fn [x] x) [Str :-> Int]))
          "This expression has type Str, but the surrounding expression expects Int.")))
  (testing "non-type errors keep their message's first line"
    (let [ex (ex-info "Something odd\nsecond line" {::u/loc '(foo)})]
      (is (= "Something odd" (first (str/split-lines (errors/format-type-error '(foo) ex))))))))

(deftest report-source-test
  (testing "caret underlines the failing application"
    (let [lines (str/split-lines (error-report '? '(inc "a")))]
      (is (some #{"  (inc \"a\")"} lines))
      (is (= "  ^^^^^^^^^" (caret-line (error-report '? '(inc "a")))))))
  (testing "caret under a symbol matches a whole token only"
    ; `x` also occurs inside the printed `Str`-free source `(ann (fn [x] x) ...)`
    ; at index 10 (the parameter), and the caret must land there.
    (let [r (error-report '[Int :-> Int] '(ann (fn [x] x) [Str :-> Int]))]
      (is (= (str "  " (str/join (repeat 10 \space)) "^") (caret-line r))))))

(deftest report-details-test
  (testing "application failure lists function and arguments"
    (let [r (error-report '? '(inc "a"))]
      (is (str/includes? r "Function: [Int :-> Int]"))
      (is (str/includes? r "Arguments:"))
      (is (str/includes? r "  \"a\" : Str"))))
  (testing "wildcard expectation is not shown"
    (is (not (str/includes? (error-report '? '(inc "a")) "Expected:"))))
  (testing "an explicit expectation is shown when the failure is an application"
    (is (str/includes? (error-report '(Seq Int) '(app id 1)) "Expected: (Seq Int)")))
  (testing "a mismatch does not repeat the expected type"
    (is (not (str/includes? (error-report '[Int :-> Int] '(ann (fn [x] x) [Str :-> Int]))
                            "Expected:")))))

(deftest interrupt-test
  (testing "formatting a type error stops when the thread is interrupted"
    (let [ex (type-err '? '(inc "a"))]
      (try
        (.interrupt (Thread/currentThread))
        (is (thrown? InterruptedException (errors/format-type-error '(inc "a") ex)))
        (finally (Thread/interrupted)))))
  (testing "the diagram stops when the thread is interrupted"
    (try
      (.interrupt (Thread/currentThread))
      (is (thrown? InterruptedException
                   (flow/data-flow-diagram '(All [a b] [[a :-> b] a :-> b])
                                           ['(All [a] [a :-> a]) 'Int]
                                           'Int)))
      (finally (Thread/interrupted))))
  (testing "without an interrupt the same calls succeed"
    (is (string? (errors/format-type-error '(inc "a") (type-err '? '(inc "a")))))))
