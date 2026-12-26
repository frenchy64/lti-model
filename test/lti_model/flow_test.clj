(ns lti-model.flow-test
  (:require [clojure.test :refer :all]
            [clojure.string :as str]
            [lti-model.core :as lti]
            [lti-model.flow :as flow]
            [lti-model.util :as u]))

; The type error thrown by checking `e` against prototype `P`, or nil if it checks.
(defn- type-err [P e]
  (try
    (lti/check-form (lti/parse-type P lti/default-opts) {} e lti/default-opts)
    nil
    (catch clojure.lang.ExceptionInfo ex
      (when (u/type-error? ex) ex))))

(defn- flow-of
  "The data flow diagram of the failing application e against prototype P."
  [P e]
  (let [data (ex-data (type-err P e))]
    (flow/data-flow-diagram (::u/function data) (map second (::u/arguments data))
                            (when-not (= '? (::u/expected data)) (::u/expected data)))))

(defn- num-of
  "The flow number of the atom with this name and role."
  [d role name]
  (->> (:atoms d)
       (filter #(and (= role (:role %)) (= name (:name %))))
       (map :num)
       first))

(deftest data-flow-only-for-polymorphic-applications
  (testing "monomorphic function: no diagram"
    (is (nil? (flow-of '? '(inc "a")))))
  (testing "wrong number of arguments: no diagram"
    (is (nil? (flow/data-flow-diagram '(All [a] [a :-> a]) ['Int 'Int] 'Int)))))

(deftest data-flow-numbering-test
  (let [d (flow-of '(Seq Int) '(app id 1))]
    (testing "numbers follow the order values flow in, from the second argument"
      ; 1 is the value 1, 2 the a in app's f parameter, which comes from it
      (is (= 1 (num-of d :arg "Int")))
      (is (= 2 (num-of d :signature "a")))
      (is (= 3 (num-of d :arg "a")))
      (is (= 7 (num-of d :expected "Int"))))
    (testing "the instance column is numbered in the same order"
      (is (= [2 5 1 6] (map (fn [a] (:num a)) (filter #(= :signature (:role %)) (:atoms d))))))
    (testing "the argument column is numbered on from the signature"
      (is (= "[3 :-> 4]" (:text (second (:columns d)))))
      (is (= "1" (:text (nth (:columns d) 2)))))))

(deftest data-flow-flows-test
  (let [d (flow-of '(Seq Int) '(app id 1))]
    (testing "flows run from each number to the next in order"
      (is (= [[1 2] [2 3] [3 4] [4 5] [5 6] [6 7]]
             (map (juxt :from :to) (:flows d)))))
    (testing "each flow is labelled with the argument or variable it comes from"
      (is (= ["a" "arg 1" "a" "arg 1" "b" "result"]
             (map :label (:flows d)))))
    (testing "the value flowing in is named by its type"
      (is (= "Int" (:from-name (first (:flows d))))))
    (testing "nothing is unaligned here"
      (is (empty? (:unaligned d))))))

(deftest data-flow-variance-test
  (let [d (flow-of '(Seq Int) '(app id 1))]
    (testing "signature positions are marked + or - by variance"
      (is (= [:+ :- :- :+] (-> d :signature :pols))))
    (testing "the marks line up with the signature's atoms"
      (let [{:keys [text cols]} (:signature d)
            ; a, b, a, b in [[a :-> b] a :-> b]
            names (map #(subs text % (inc %)) cols)]
        (is (= ["a" "b" "a" "b"] (filter #(#{"a" "b"} %) names)))))))

(deftest data-flow-bounds-test
  (let [d (flow-of '(Seq Int) '(app id 1))]
    (testing "bounds come from the flows into and out of each variable"
      ; no upper bound is an empty list; "Any" is only printed
      (is (= [{:var "a" :lower ["Int"] :upper []}
              {:var "b" :lower ["a"] :upper ["Int"]}]
             (:bounds d))))))

(deftest data-flow-render-test
  (let [d (flow-of '(Seq Int) '(app id 1))
        text (flow/render-data-flow d)]
    (testing "the rendering shows the numbered instance and the flows"
      (is (str/includes? text "[[2 :-> 5] 1 :-> 6]"))
      (is (str/includes? text "1 Int          -> 2 a"))
      (is (str/includes? text "  Int <: a <: Any")))
    (testing "rendering is a pure function of the data"
      (is (= text (flow/render-data-flow (flow-of '(Seq Int) '(app id 1))))))))

; core_test.clj: ((comp (fn [x] x) (fn [x] x)) 1) against (Seq Int).
; The comp's intermediate variable b is a node of the flow, since it carries
; the value from the first identity function to the second.
(deftest data-flow-comp-test
  (let [d (flow-of '(Seq Int) '((comp (fn [x] x) (fn [x] x)) 1))]
    (testing "a diagram is produced for the failing application"
      (is (some? d)))
    (testing "the instance is numbered as in the diagram: (comp ...) : [1 -> 6]"
      (is (= "[1 :-> 6]" (:text (first (:columns d))))))
    (testing "the intermediate variable b is a numbered node of the signature"
      (is (= 3 (num-of d :signature "b"))))
    (testing "the chain of flows runs through a, b and c to the expected Int"
      (is (= [{:from 1 :from-name "Int" :to 2 :to-name "a" :label "a"}
              {:from 3 :from-name "b" :to 4 :to-name "b" :label "b"}
              {:from 5 :from-name "c" :to 6 :to-name "c" :label "c"}
              {:from 6 :from-name "c" :to 7 :to-name "Int" :label "result"}]
             (map #(dissoc % :dir) (:flows d)))))
    (testing "bounds: a is Int, c is at most Int, b is unconstrained"
      (is (= [{:var "a" :lower ["Int"] :upper []}
              {:var "b" :lower [] :upper []}
              {:var "c" :lower [] :upper ["Int"]}]
             (:bounds d))))
    (testing "nothing is unaligned here"
      (is (empty? (:unaligned d))))))
