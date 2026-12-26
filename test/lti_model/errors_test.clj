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
  (testing "the function and the argument are highlighted as [1] and [2], and the call is described"
    (let [top '(inc "a")
          r (error-report '? top)
          src (pr-str top)
          caret (fn [n] (first (filter #(str/ends-with? % (str "[" n "]")) (str/split-lines r))))]
      (is (= (+ 2 (str/index-of src "inc")) (str/index-of (caret 1) "^")))
      (is (= (+ 2 (str/index-of src "\"a\"")) (str/index-of (caret 2) "^")))
      (is (str/includes? r "(inc \"a\") passes [2] \"a\" to [1] inc, which expects Int, but \"a\" has type Str.")))))

(deftest report-labels-test
  (let [top '(app (fn [x] (inc x)) "a")
        r (error-report '? top)]
    (testing "\"a\" is labelled, and the sentence connects it to inc"
      (is (str/includes? r "(inc \"a\") passes [2] \"a\" to [1] inc, which expects Int, but \"a\" has type Str.")))
    (testing "the function and the value are highlighted"
      (let [caret (fn [n] (first (filter #(str/ends-with? % (str "[" n "]")) (str/split-lines r))))]
        (is (= (+ 2 (str/index-of (pr-str top) "inc")) (str/index-of (caret 1) "^")))
        (is (= (+ 2 (str/index-of (pr-str top) "\"a\"")) (str/index-of (caret 2) "^")))))))

(deftest report-two-level-lambdas-test
  (testing "the inner call is described, with the function and the argument it receives"
    (let [top '(app (fn [x] (app (fn [y] (inc y)) x)) "a")
          r (error-report '? top)
          caret (fn [n] (first (filter #(str/ends-with? % (str "[" n "]")) (str/split-lines r))))]
      (is (str/includes? r "(inc \"a\") passes [2] \"a\" to [1] inc, which expects Int, but \"a\" has type Str."))
      (is (= (+ 2 (str/index-of (pr-str top) "\"a\"")) (str/index-of (caret 2) "^")))))
  (testing "an argument computed inside the outer lambda is traced the same way"
    (let [r (error-report '? '(app (fn [x] (app (fn [y] (inc y)) (inc x))) "a"))]
      (is (str/includes? r "(inc \"a\") passes [2] \"a\" to [1] inc, which expects Int, but \"a\" has type Str.")))))

(deftest report-latest-repl-interaction-test
  ; (app (fn [x] (app inc x)) "a"): inc is passed to app, and "a" reaches it through x
  (let [top '(app (fn [x] (app inc x)) "a")
        r (error-report '? top)
        lines (str/split-lines r)
        src (pr-str top)]
    (testing "the inner application is described, with inc as the function"
      (is (str/includes? r "(inc \"a\") passes [2] \"a\" to [1] inc, which expects Int, but \"a\" has type Str.")))
    (testing "the function and the value each have a caret line"
      (let [caret (fn [n] (first (filter #(str/ends-with? % (str "[" n "]")) lines)))]
        (is (= (+ 2 (str/index-of src "inc")) (str/index-of (caret 1) "^")))
        (is (= (+ 2 (str/index-of src "\"a\"")) (str/index-of (caret 2) "^")))))
    (testing "the diagram names the three arguments and the flows from \"a\" to the parameter"
      (is (str/includes? r "1 Str          -> 2 a            a"))
      (is (str/includes? r "2 a            -> 3 Int          arg 1")))
    (testing "step-through has the four flows of the diagram"
      (let [w (errors/flow-walk top (type-err '? top))]
        (is (= 4 (count (:steps w))))
        (is (= [1 2] [(get-in (first (:steps w)) [:flow :from])
                      (get-in (first (:steps w)) [:flow :to])]))))))

(deftest report-linked-mismatch-test
  ; (ann ((fn [x] x) 1) Str): the expected Str is in the annotation, the Int comes from 1
  (let [top '(ann ((fn [x] x) 1) Str)
        r (error-report '? top)
        lines (str/split-lines r)
        src (pr-str top)
        caret (fn [n] (first (filter #(str/ends-with? % (str "[" n "]")) lines)))
        col (fn [part] (+ 2 (str/index-of src part)))]
    (testing "the expected type, the value's origin and the mismatched form are numbered"
      (is (str/includes? r "[1] Str is the expected type, from the annotation."))
      (is (str/includes? r "[2] 1 is passed to a function as x, which has type Int."))
      (is (str/includes? r "[3] x has type Int, but [1] expects Str.")))
    (testing "each label's caret is under its own form, not under the parameter"
      (is (= (col "Str") (str/index-of (caret 1) "^")))
      (is (= (+ 2 (str/index-of src "1)")) (str/index-of (caret 2) "^")))
      (is (= (+ 2 (str/last-index-of src "x")) (str/index-of (caret 3) "^"))))))

(deftest report-mismatch-without-annotation-test
  ; the expected type is the surrounding one, so there is no annotation to link to
  (let [r (error-report 'Str '((fn [x] x) 1))]
    (is (str/includes? r "[1] 1 is passed to a function as x, which has type Int."))
    (is (str/includes? r "[2] x has type Int, but the surrounding expression expects Str."))
    (is (not (str/includes? r "from the annotation")))))

(deftest report-let-bound-lambda-test
  ; (let [f (fn [x] (inc x))] (f "a")): "a" reaches inc through the call to f
  (let [top '(let [f (fn [x] (inc x))] (f "a"))
        r (error-report '? top)]
    (testing "the call inside the lambda is described, with the argument it receives"
      (is (str/includes? r "(inc \"a\") passes [2] \"a\" to [1] inc, which expects Int, but \"a\" has type Str.")))))

(deftest report-invoke-non-function-test
  (testing "calling a let-bound non-function labels the binding and the call"
    (let [top '(let [f 1] (f "a"))
          r (error-report '? top)]
      (is (str/starts-with? r "Cannot invoke Int"))
      (is (str/includes? r "[1] 1 is bound to f, which has type Int."))
      (is (str/includes? r "[2] (f \"a\") calls f, which has type Int, but only functions can be called."))))
  (testing "shadowing: the binding in scope at the call is the later one, so the lambda is not used"
    (let [top '(let [f (fn [x] (inc x)) f 1] (f "a"))
          r (error-report '? top)]
      (is (str/includes? r "[1] 1 is bound to f, which has type Int."))
      (is (not (str/includes? r "[1] (fn")))))
  (testing "a parameter that shadows a let name is not treated as the let's binding"
    (let [top '(let [f 1] ((fn [f] (f "a")) 2))
          r (error-report '? top)]
      (is (str/starts-with? r "Cannot invoke Int"))
      (is (not (str/includes? r "[1] 1 is bound to f")))
      (is (not (str/includes? r "[2] (f \"a\")"))))))

(deftest report-closure-argument-not-blamed-test
  ; (map (fn [x] y) 1): the lambda is symbolic and fits any shape, so the 1 is what fails
  (let [top '(map (fn [x] y) 1)
        r (error-report '? top)]
    (testing "the bad argument is described against the parameter type it does not fit"
      (is (str/includes? r "(map (fn [x] y) 1) passes [2] 1 to [1] map, which expects (Seq a), but 1 has type Int.")))
    (testing "the closure is not highlighted or named as a cause"
      (is (not (str/includes? r "[1] (fn")))
      (is (not (str/includes? r "(fn [x] y) passes"))))
    (testing "the closure is still listed among the arguments, for reference"
      (is (str/includes? r "(fn [x] y) : (Closure {} (fn [x] y))")))))

(deftest report-collection-element-source-test
  ; (map (fn [x] (inc x)) [1 "a"]): the call inside the lambda is the one that fails
  (let [top '(map (fn [x] (inc x)) [1 "a"])
        r (error-report '? top)]
    (testing "the call inside the lambda is described, not the outer map"
      (is (str/includes? r "(inc \"a\") passes [2] \"a\" to [1] inc, which expects Int, but \"a\" has type Str.")))))

(deftest report-nested-map-source-test
  ; (map (fn [x] (map inc [x])) [1 "a"]): the inner call fails, and [x] is its argument
  (let [top '(map (fn [x] (map inc [x])) [1 "a"])
        r (error-report '? top)
        src (pr-str top)
        caret (fn [n] (first (filter #(str/ends-with? % (str "[" n "]")) (str/split-lines r))))]
    (testing "\"a\" is labelled, and the sentence connects it to inc in the inner call"
      (is (str/includes? r "[2] \"a\" reaches [1] inc, which expects Int, but \"a\" has type Str.")))
    (testing "inc and the source \"a\" are highlighted"
      (is (= (+ 2 (str/index-of src "inc")) (str/index-of (caret 1) "^")))
      (is (= (+ 2 (str/index-of src "\"a\"")) (str/index-of (caret 2) "^"))))))

(deftest report-parameter-function-resolved-test
  ; (map (fn [x] (map (fn [f] (f "a")) [x])) [inc]): f receives inc through x
  (let [top '(map (fn [x] (map (fn [f] (f "a")) [x])) [inc])
        r (error-report '? top)
        src (pr-str top)
        caret (fn [n] (first (filter #(str/ends-with? % (str "[" n "]")) (str/split-lines r))))]
    (testing "the call shows the function it receives, inc, rather than the parameter f"
      (is (str/includes? r "(inc \"a\") passes [2] \"a\" to [1] inc, which expects Int, but \"a\" has type Str.")))
    (testing "inc in the vector and \"a\" are highlighted"
      (is (= (+ 2 (str/last-index-of src "inc")) (str/index-of (caret 1) "^")))
      (is (= (+ 2 (str/index-of src "\"a\"")) (str/index-of (caret 2) "^"))))))

(deftest report-app-parameter-function-resolved-test
  ; (map (fn [x] (map (fn [f] (app f "a")) [x])) [inc]): (app f "a") applies f, which is inc
  (let [top '(map (fn [x] (map (fn [f] (app f "a")) [x])) [inc])
        r (error-report '? top)]
    (testing "the app call is shown as the call it makes, with inc in function position"
      (is (str/includes? r "(inc \"a\") passes [2] \"a\" to [1] inc, which expects Int, but \"a\" has type Str.")))))

(deftest report-operator-operand-order-test
  ; (map (fn [x] (map (fn [f] (app inc f)) [x])) ["a"]): inc is the operator, f the operand
  (let [top '(map (fn [x] (map (fn [f] (app inc f)) [x])) ["a"])
        r (error-report '? top)]
    (testing "the call keeps inc as the operator, with \"a\" as the operand"
      (is (str/includes? r "(inc \"a\") passes [2] \"a\" to [1] inc, which expects Int, but \"a\" has type Str.")))
    (testing "the operand is not shown as the parameter f"
      (is (not (str/includes? r "(app inc f) passes"))))))

(deftest report-let-bound-lambda-passed-to-map-test
  ; (let [f (fn [x] (map inc [x]))] (map f [1 "a"])): f receives "a" from the vector
  (let [top '(let [f (fn [x] (map inc [x]))] (map f [1 "a"]))
        r (error-report '? top)]
    (testing "\"a\" is labelled as the source, and the sentence connects it to inc"
      (is (str/includes? r "[2] \"a\" reaches [1] inc, which expects Int, but \"a\" has type Str.")))
    (testing "the highlighted value is the element, not the vector"
      (is (= (+ 2 (str/index-of (pr-str top) "\"a\"")) (str/index-of (first (filter #(str/ends-with? % "[2]") (str/split-lines r))) "^"))))))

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

(defn- walk-of [P top]
  (errors/flow-walk top (type-err P top)))

(deftest segments-test
  (testing "pieces are cut at the spans, and adjacent pieces of one kind are joined"
    (is (= [{:text "ab" :marked? false} {:text "cd" :marked? true} {:text "e" :marked? false}]
           (errors/segments "abcde" [[2 4]]))))
  (testing "no spans: one unmarked piece; empty text: no pieces"
    (is (= [{:text "abc" :marked? false}] (errors/segments "abc" [])))
    (is (= [] (errors/segments "" [[0 0]])))))

(deftest flow-walk-data-test
  (let [top '((comp (fn [x] x) (fn [x] x)) 1)
        w (walk-of '(Seq Int) top)]
    (testing "one step per flow, in flow order"
      (is (= [[1 2] [3 4] [5 6] [6 7]] (map (fn [s] [(get-in s [:flow :from]) (get-in s [:flow :to])])
                                            (:steps w)))))
    (testing "the source is the whole top-level form"
      (is (= (pr-str top) (:src w))))
    (testing "the first step's span is the argument 1"
      (is (= [[(str/index-of (:src w) "1") (inc (str/index-of (:src w) "1"))]]
             (:spans (first (:steps w))))))
    (testing "the result step's span is the failing application"
      (is (= [[0 (count (:src w))]] (:spans (last (:steps w))))))))

(deftest step-frame-test
  (let [w (walk-of '(Seq Int) '((comp (fn [x] x) (fn [x] x)) 1))
        marked (fn [segs] (apply str (for [{:keys [text marked?]} segs] (if marked? (str "[" text "]") text))))]
    (testing "the frame numbers its steps"
      (is (= [0 4] [(:index (errors/step-frame w 0)) (:count (errors/step-frame w 0))])))
    (testing "step 1 marks the argument in the source and the atoms of its flow in the shapes"
      (let [f (errors/step-frame w 0)]
        (is (= "((comp (fn [x] x) (fn [x] x)) [1])" (marked (:source f))))
        (is (= ["signature: [[a] :-> c]" "arg 1: [Int]" "expected: (Seq Int)"]
               (map (fn [{:keys [title segments]}] (str title ": " (marked segments))) (:shapes f))))))
    (testing "the flows list has each flow once, with only the step's flow current"
      (let [f (errors/step-frame w 2)]
        (is (= [false false true false] (map :current? (:flows f))))))
    (testing "a step's frame does not mark the atoms of other flows"
      (let [f (errors/step-frame w 2)]
        (is (= "[a :-> [c]]" (marked (:segments (first (:shapes f))))))))))

(deftest variable-step-marks-input-occurrence-test
  (testing "a variable's flow highlights its input occurrence in the signature, not its output"
    (let [w (walk-of '? '(ann (id 1) Str))
          sig (fn [i] (apply str (for [{:keys [text marked?]} (:segments (first (:shapes (errors/step-frame w i))))]
                                   (if marked? (str "[" text "]") text))))]
      (is (= "[[a] :-> a]" (sig 0)))
      (is (= "[a :-> [a]]" (sig 1))))))
