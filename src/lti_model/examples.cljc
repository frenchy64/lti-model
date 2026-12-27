;; GENERATED from test/lti_model/core_test.cljc by the measurement scripts: do not edit by hand.
;; The expressions are the arguments of its tc, tc-err and evl calls (a tc with an expected
;; type P is the expression annotated as (ann e P)). Smallest first.
(ns lti-model.examples
  "Ready-made expressions for the language, each a map:
     :expr          the expression, as a form
     :name          a short name
     :explanation   what it is, and where it comes from in the test suite
     :type-checks?  whether the checker accepts it
     :diverges?     whether it ran out of fuel even at 100000 when run (so it probably
                    loops; only when it type checks)
     :fuel          about how much fuel checking and running it needs, from measurement: a
                    number, or the string 100+ when it needs more than 100 (see lti-model.util)")

(def examples
  [   {:name "check-test 1"
    :expr '1
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 5}

      {:name "check-test 2"
    :expr '[1 2]
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 10}

      {:name "check-test 3"
    :expr '(id 1)
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 4"
    :expr '(+ 1 2)
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 20}

      {:name "eval-test 5"
    :expr '(+ 1 1)
    :explanation "From core_test.cljc, eval-test. The test evaluates it."
    :type-checks? true :diverges? false :fuel 20}

      {:name "eval-test 6"
    :expr '(inc 1)
    :explanation "From core_test.cljc, eval-test. The test evaluates it."
    :type-checks? true :diverges? false :fuel 10}

      {:name "overload-first-order 7"
    :expr '(+' 1 2)
    :explanation "From core_test.cljc, overload-first-order."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 8"
    :expr '(mapT inc)
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 9"
    :expr '(app id 1)
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 20}

      {:name "overload-higher-order 10"
    :expr '(app0 inc')
    :explanation "From core_test.cljc, overload-higher-order."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 11"
    :expr '(ann 1 Int)
    :explanation "From core_test.cljc, check-test. The test expects the type Int."
    :type-checks? true :diverges? false :fuel 10}

      {:name "check-test 12"
    :expr '(mapT inc')
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 20}

      {:name "reduce-test 13"
    :expr '(appid id 0)
    :explanation "From core_test.cljc, reduce-test."
    :type-checks? true :diverges? false :fuel 20}

      {:name "overload-higher-order 14"
    :expr '(app inc' 1)
    :explanation "From core_test.cljc, overload-higher-order."
    :type-checks? true :diverges? false :fuel 20}

      {:name "reserved-symbol-test 15"
    :expr '(fn [fn] fn)
    :explanation "From core_test.cljc, reserved-symbol-test."
    :type-checks? false :diverges? false :fuel 1}

      {:name "overload-higher-order 16"
    :expr '(app2 +' 1 2)
    :explanation "From core_test.cljc, overload-higher-order."
    :type-checks? true :diverges? false :fuel 20}

      {:name "reserved-symbol-test 17"
    :expr '(fn [let] let)
    :explanation "From core_test.cljc, reserved-symbol-test."
    :type-checks? false :diverges? false :fuel 1}

      {:name "reserved-symbol-test 18"
    :expr '(fn [ann] ann)
    :explanation "From core_test.cljc, reserved-symbol-test."
    :type-checks? false :diverges? false :fuel 1}

      {:name "check-test 19"
    :expr '(comp inc inc)
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 20"
    :expr '(fn [x] [1 2])
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 5}

      {:name "reserved-symbol-test 21"
    :expr '(fn [fn*] fn*)
    :explanation "From core_test.cljc, reserved-symbol-test."
    :type-checks? false :diverges? false :fuel 1}

      {:name "reserved-symbol-test 22"
    :expr '(let [fn 1] fn)
    :explanation "From core_test.cljc, reserved-symbol-test."
    :type-checks? false :diverges? false :fuel 5}

      {:name "check-test 23"
    :expr '(ann [1 2] Int)
    :explanation "From core_test.cljc, check-test. The test expects the type Int."
    :type-checks? false :diverges? false :fuel 10}

      {:name "check-test 24"
    :expr '(ann (id 1) Int)
    :explanation "From core_test.cljc, check-test. The test expects the type Int."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 25"
    :expr '(+ (fn [x] 1) 2)
    :explanation "From core_test.cljc, check-test."
    :type-checks? false :diverges? false :fuel 10}

      {:name "reserved-symbol-test 26"
    :expr '(let [fn* 1] fn*)
    :explanation "From core_test.cljc, reserved-symbol-test."
    :type-checks? false :diverges? false :fuel 5}

      {:name "fancy-polymorphic-upcast 27"
    :expr '(mapT (fn [x] x))
    :explanation "From core_test.cljc, fancy-polymorphic-upcast."
    :type-checks? true :diverges? false :fuel 20}

      {:name "overload-first-order 28"
    :expr '(ann (+ 1 2) Num)
    :explanation "From core_test.cljc, overload-first-order. The test expects the type Num."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 29"
    :expr '(app0 (fn [x] x))
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 20}

      {:name "reserved-symbol-test 30"
    :expr '(let [ann 1] ann)
    :explanation "From core_test.cljc, reserved-symbol-test."
    :type-checks? false :diverges? false :fuel 5}

      {:name "reserved-symbol-test 31"
    :expr '(let [let 1] let)
    :explanation "From core_test.cljc, reserved-symbol-test."
    :type-checks? false :diverges? false :fuel 5}

      {:name "overload-first-order 32"
    :expr '(+' (ann 1 Num) 2)
    :explanation "From core_test.cljc, overload-first-order."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 33"
    :expr '((fn [x] [1 2]) 1)
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 34"
    :expr '(app (fn [x] x) 1)
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 20}

      {:name "overload-first-order 35"
    :expr '(+' 1 (ann 2 Num))
    :explanation "From core_test.cljc, overload-first-order."
    :type-checks? true :diverges? false :fuel 20}

      {:name "overload-first-order 36"
    :expr '(ann (+' 1 2) Num)
    :explanation "From core_test.cljc, overload-first-order. The test expects the type Num."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 37"
    :expr '(ann [1 2] (Seq ?))
    :explanation "From core_test.cljc, check-test. The test expects the type (Seq ?)."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 38"
    :expr '(ann (app id 1) Int)
    :explanation "From core_test.cljc, check-test. The test expects the type Int."
    :type-checks? true :diverges? false :fuel 50}

      {:name "check-test 39"
    :expr '(ann (id 1) (Seq Int))
    :explanation "From core_test.cljc, check-test. The test expects the type (Seq Int)."
    :type-checks? false :diverges? false :fuel 10}

      {:name "overload-higher-order 40"
    :expr '(app inc' (ann 1 Num))
    :explanation "From core_test.cljc, overload-higher-order."
    :type-checks? true :diverges? false :fuel 50}

      {:name "check-test 41"
    :expr '(app (fn [x] [1 2]) 1)
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "id-cast-test 42"
    :expr '(ann id [Any :-> Any])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [Any :-> Any]."
    :type-checks? true :diverges? false :fuel 20}

      {:name "overload-higher-order 43"
    :expr '(app2 +' 1 (ann 2 Num))
    :explanation "From core_test.cljc, overload-higher-order."
    :type-checks? true :diverges? false :fuel 50}

      {:name "check-test 44"
    :expr '(ann ((fn [x] x) 2) Int)
    :explanation "From core_test.cljc, check-test. The test expects the type Int."
    :type-checks? true :diverges? false :fuel 20}

      {:name "kami89-3.1 45"
    :expr '(fn [x] (fn [z] (z x x)))
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 5}

      {:name "overload-higher-order 46"
    :expr '(app (fn [x] (+' 1 x)) 2)
    :explanation "From core_test.cljc, overload-higher-order."
    :type-checks? true :diverges? false :fuel 50}

      {:name "id-cast-test 47"
    :expr '(ann id [Int :-> Nothing])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [Int :-> Nothing]."
    :type-checks? false :diverges? false :fuel 10}

      {:name "check-test 48"
    :expr '(ann (app id 1) (Seq Int))
    :explanation "From core_test.cljc, check-test. The test expects the type (Seq Int)."
    :type-checks? false :diverges? false :fuel 20}

      {:name "id-cast-test 49"
    :expr '(ann id [Any :-> Nothing])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [Any :-> Nothing]."
    :type-checks? false :diverges? false :fuel 10}

      {:name "check-test 50"
    :expr '(ann ((fn [x] [x]) 2) Int)
    :explanation "From core_test.cljc, check-test. The test expects the type Int."
    :type-checks? false :diverges? false :fuel 20}

      {:name "id-cast-test 51"
    :expr '(let [f (fn [x] x)] (f 1))
    :explanation "From core_test.cljc, id-cast-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "id-cast-test 52"
    :expr '(ann id [Nothing :-> Any])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [Nothing :-> Any]."
    :type-checks? true :diverges? false :fuel 20}

      {:name "id-cast-test 53"
    :expr '(ann id [Nothing :-> Int])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [Nothing :-> Int]."
    :type-checks? true :diverges? false :fuel 20}

      {:name "id-cast-test 54"
    :expr '(let [f (fn [f] f)] (f f))
    :explanation "From core_test.cljc, id-cast-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "overload-first-order 55"
    :expr '(+ (ann 1 Num) (ann 2 Num))
    :explanation "From core_test.cljc, overload-first-order."
    :type-checks? false :diverges? false :fuel 20}

      {:name "check-test 56"
    :expr '(comp (fn [x] x) (fn [x] x))
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "check-test 57"
    :expr '(ann (app (fn [x] x) 1) Int)
    :explanation "From core_test.cljc, check-test. The test expects the type Int."
    :type-checks? true :diverges? false :fuel 50}

      {:name "overload-first-order 58"
    :expr '(+' (ann 1 Num) (ann 2 Num))
    :explanation "From core_test.cljc, overload-first-order."
    :type-checks? true :diverges? false :fuel 50}

      {:name "check-test 59"
    :expr '(ann (fn [x] 1) [? :-> Int])
    :explanation "From core_test.cljc, check-test. The test expects the type [? :-> Int]."
    :type-checks? true :diverges? false :fuel 10}

      {:name "kami89-3.1 60"
    :expr '((fn [x] (fn [z] (z x x))) 1)
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 61"
    :expr '(ann (fn [x] x) [Int :-> Int])
    :explanation "From core_test.cljc, check-test. The test expects the type [Int :-> Int]."
    :type-checks? true :diverges? false :fuel 10}

      {:name "id-cast-test 62"
    :expr '(let [f (fn [x] x)] ((f f) 1))
    :explanation "From core_test.cljc, id-cast-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "self-application 63"
    :expr '(let [f (fn [f] (f f))] (f f))
    :explanation "From core_test.cljc, self-application."
    :type-checks? false :diverges? false :fuel "100+"}

      {:name "id-cast-test 64"
    :expr '(ann id [Nothing :-> Nothing])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [Nothing :-> Nothing]."
    :type-checks? true :diverges? false :fuel 20}

      {:name "reduce-test 65"
    :expr '(reduce (fn [x y] x) 0 [1 2 3])
    :explanation "From core_test.cljc, reduce-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "self-application 66"
    :expr '((fn [f] (f f)) (fn [f] (f f)))
    :explanation "From core_test.cljc, self-application."
    :type-checks? false :diverges? false :fuel "100+"}

      {:name "check-test 67"
    :expr '(ann (fn [x] [1 2]) [? :-> Int])
    :explanation "From core_test.cljc, check-test. The test expects the type [? :-> Int]."
    :type-checks? false :diverges? false :fuel 10}

      {:name "check-test 68"
    :expr '((comp (fn [x] x) (fn [x] x)) 1)
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "id-cast-test 69"
    :expr '(ann id (All [a b c] [a :-> a]))
    :explanation "From core_test.cljc, id-cast-test. The test expects the type (All [a b c] [a :-> a])."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 70"
    :expr '(comp (fn [x] x) (fn [x] (x x)))
    :explanation "From core_test.cljc, check-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "eval-test 71"
    :expr '((ann (fn [x] x) [Any :-> Any]) 1)
    :explanation "From core_test.cljc, eval-test. The test evaluates it."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 72"
    :expr '(ann (comp inc inc) [Int :-> Int])
    :explanation "From core_test.cljc, check-test. The test expects the type [Int :-> Int]."
    :type-checks? true :diverges? false :fuel 50}

      {:name "check-test 73"
    :expr '(ann (fn [x] x) [Int :-> Nothing])
    :explanation "From core_test.cljc, check-test. The test expects the type [Int :-> Nothing]."
    :type-checks? false :diverges? false :fuel 5}

      {:name "check-test 74"
    :expr '(ann (fn [x] [1 2]) [Int :-> Int])
    :explanation "From core_test.cljc, check-test. The test expects the type [Int :-> Int]."
    :type-checks? false :diverges? false :fuel 10}

      {:name "check-test 75"
    :expr '(ann (app (fn [x] x) 1) (Seq Int))
    :explanation "From core_test.cljc, check-test. The test expects the type (Seq Int)."
    :type-checks? false :diverges? false :fuel 20}

      {:name "overload-higher-order 76"
    :expr '(app (fn [x] (+' 1 x)) (ann 2 Num))
    :explanation "From core_test.cljc, overload-higher-order."
    :type-checks? true :diverges? false :fuel 50}

      {:name "check-test 77"
    :expr '(ann (app0 (fn [x] x)) [Int :-> ?])
    :explanation "From core_test.cljc, check-test. The test expects the type [Int :-> ?]."
    :type-checks? true :diverges? false :fuel 50}

      {:name "id-cast-test 78"
    :expr '(ann (fn [x] x) (All [a] [a :-> a]))
    :explanation "From core_test.cljc, id-cast-test. The test expects the type (All [a] [a :-> a])."
    :type-checks? true :diverges? false :fuel 10}

      {:name "id-cast-test 79"
    :expr '(ann id (All [a b] [(I a b) :-> a]))
    :explanation "From core_test.cljc, id-cast-test. The test expects the type (All [a b] [(I a b) :-> a])."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 80"
    :expr '(ann (app (fn [x] [1 2]) 1) (Seq ?))
    :explanation "From core_test.cljc, check-test. The test expects the type (Seq ?)."
    :type-checks? true :diverges? false :fuel 50}

      {:name "id-cast-test 81"
    :expr '(ann id (All [a b] [a :-> (I a b)]))
    :explanation "From core_test.cljc, id-cast-test. The test expects the type (All [a b] [a :-> (I a b)])."
    :type-checks? false :diverges? false :fuel 10}

      {:name "kami89-3.1 82"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] P)
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 83"
    :expr '(ann (app0 (fn [x] x)) [Int :-> Int])
    :explanation "From core_test.cljc, check-test. The test expects the type [Int :-> Int]."
    :type-checks? true :diverges? false :fuel 50}

      {:name "check-test 84"
    :expr '(ann (app0 (fn [x] x)) [Num :-> Num])
    :explanation "From core_test.cljc, check-test. The test expects the type [Num :-> Num]."
    :type-checks? true :diverges? false :fuel 50}

      {:name "check-test 85"
    :expr '(ann (fn [x] [1 2]) [? :-> (Seq Int)])
    :explanation "From core_test.cljc, check-test. The test expects the type [? :-> (Seq Int)]."
    :type-checks? true :diverges? false :fuel 20}

      {:name "polymorphic-upcast 86"
    :expr '(ann app (All [a] [[a :-> a] a :-> a]))
    :explanation "From core_test.cljc, polymorphic-upcast. The test expects the type (All [a] [[a :-> a] a :-> a])."
    :type-checks? true :diverges? false :fuel 20}

      {:name "reduce-test 87"
    :expr '(ann appid [[Int :-> Int] Int :-> Int])
    :explanation "From core_test.cljc, reduce-test. The test expects the type [[Int :-> Int] Int :-> Int]."
    :type-checks? true :diverges? false :fuel 20}

      {:name "reduce-test 88"
    :expr '(reduce (fn [x y] (ann x Num)) 0 [1 2 3])
    :explanation "From core_test.cljc, reduce-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "polymorphic-upcast 89"
    :expr '(ann app (All [b a] [[a :-> b] a :-> b]))
    :explanation "From core_test.cljc, polymorphic-upcast. The test expects the type (All [b a] [[a :-> b] a :-> b])."
    :type-checks? true :diverges? false :fuel 20}

      {:name "reduce-test 90"
    :expr '(reduce (fn [x y] (ann x Int)) 0 [1 2 3])
    :explanation "From core_test.cljc, reduce-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "kami89-3.1 91"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (P 1))
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 20}

      {:name "id-cast-test 92"
    :expr '(ann id (All [a b] [(I a b) :-> (I b a)]))
    :explanation "From core_test.cljc, id-cast-test. The test expects the type (All [a b] [(I a b) :-> (I b a)])."
    :type-checks? true :diverges? false :fuel 20}

      {:name "id-cast-test 93"
    :expr '(ann id (All [a b] [(I a b) :-> (I a b)]))
    :explanation "From core_test.cljc, id-cast-test. The test expects the type (All [a b] [(I a b) :-> (I a b)])."
    :type-checks? true :diverges? false :fuel 20}

      {:name "id-cast-test 94"
    :expr '(ann id (All [a b] [(U a b) :-> (U a b)]))
    :explanation "From core_test.cljc, id-cast-test. The test expects the type (All [a b] [(U a b) :-> (U a b)])."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 95"
    :expr '(ann (fn [a b c] c) [Int :-> Int :-> Int])
    :explanation "From core_test.cljc, check-test. The test expects the type [Int :-> Int :-> Int]."
    :type-checks? false :diverges? false :fuel 1}

      {:name "check-test 96"
    :expr '(ann (fn [f] (f 1)) [[Int :-> ?] :-> Int])
    :explanation "From core_test.cljc, check-test. The test expects the type [[Int :-> ?] :-> Int]."
    :type-checks? true :diverges? false :fuel 20}

      {:name "check-test 97"
    :expr '(ann ((comp (fn [x] x) (fn [x] x)) 1) Int)
    :explanation "From core_test.cljc, check-test. The test expects the type Int."
    :type-checks? true :diverges? false :fuel 50}

      {:name "polymorphic-upcast 98"
    :expr '(ann app (All [a b] [[a :-> Int] a :-> b]))
    :explanation "From core_test.cljc, polymorphic-upcast. The test expects the type (All [a b] [[a :-> Int] a :-> b])."
    :type-checks? false :diverges? false :fuel 10}

      {:name "polymorphic-upcast 99"
    :expr '(ann app (All [a] [[a :-> Int] a :-> Int]))
    :explanation "From core_test.cljc, polymorphic-upcast. The test expects the type (All [a] [[a :-> Int] a :-> Int])."
    :type-checks? true :diverges? false :fuel 20}

      {:name "polymorphic-upcast 100"
    :expr '(ann app (All [b] [[Int :-> b] Int :-> b]))
    :explanation "From core_test.cljc, polymorphic-upcast. The test expects the type (All [b] [[Int :-> b] Int :-> b])."
    :type-checks? true :diverges? false :fuel 20}

      {:name "id-cast-test 101"
    :expr '(ann id (All [a b c] [(U a b) :-> (U a c)]))
    :explanation "From core_test.cljc, id-cast-test. The test expects the type (All [a b c] [(U a b) :-> (U a c)])."
    :type-checks? false :diverges? false :fuel 20}

      {:name "id-cast-test 102"
    :expr '(ann (let [id (fn [a] a)] id) [Int :-> Int])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [Int :-> Int]."
    :type-checks? true :diverges? false :fuel 20}

      {:name "id-cast-test 103"
    :expr '(ann (fn [f] (f 1)) [[Int :-> Any] :-> Any])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [[Int :-> Any] :-> Any]."
    :type-checks? true :diverges? false :fuel 20}

      {:name "id-cast-test 104"
    :expr '(ann id (All [a b c] [(I a c) :-> (I a b)]))
    :explanation "From core_test.cljc, id-cast-test. The test expects the type (All [a b c] [(I a c) :-> (I a b)])."
    :type-checks? false :diverges? false :fuel 20}

      {:name "id-cast-test 105"
    :expr '(let [f (ann id (All [a] [a :-> a]))] (f 1))
    :explanation "From core_test.cljc, id-cast-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "polymorphic-upcast 106"
    :expr '(ann app (All [a] [[a :-> Int] Int :-> Int]))
    :explanation "From core_test.cljc, polymorphic-upcast. The test expects the type (All [a] [[a :-> Int] Int :-> Int])."
    :type-checks? false :diverges? false :fuel 10}

      {:name "kami89-3.1 107"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (P (P 1)))
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 50}

      {:name "id-cast-test 108"
    :expr '(let [f (ann id (All [a b] [a :-> b]))] (f 1))
    :explanation "From core_test.cljc, id-cast-test."
    :type-checks? false :diverges? false :fuel 10}

      {:name "check-test 109"
    :expr '(ann (comp (fn [x] x) (fn [x] x)) [? :-> Int])
    :explanation "From core_test.cljc, check-test. The test expects the type [? :-> Int]."
    :type-checks? true :diverges? false :fuel 50}

      {:name "id-cast-test 110"
    :expr '(ann id (All [a b c] [(I a b c) :-> (I a c)]))
    :explanation "From core_test.cljc, id-cast-test. The test expects the type (All [a b c] [(I a b c) :-> (I a c)])."
    :type-checks? true :diverges? false :fuel 50}

      {:name "check-test 111"
    :expr '(ann (comp (fn [x] x) (fn [x] x)) [? :-> Any])
    :explanation "From core_test.cljc, check-test. The test expects the type [? :-> Any]."
    :type-checks? true :diverges? false :fuel 50}

      {:name "eval-test 112"
    :expr '((let [a 1] (ann (fn [x] a) [Any :-> Any])) 2)
    :explanation "From core_test.cljc, eval-test. The test evaluates it."
    :type-checks? true :diverges? false :fuel 50}

      {:name "polymorphic-upcast 113"
    :expr '(ann app (All [a1 b1] [[b1 :-> a1] b1 :-> b1]))
    :explanation "From core_test.cljc, polymorphic-upcast. The test expects the type (All [a1 b1] [[b1 :-> a1] b1 :-> b1])."
    :type-checks? false :diverges? false :fuel 10}

      {:name "polymorphic-upcast 114"
    :expr '(ann app (All [a1 b1] [[a1 :-> b1] b1 :-> a1]))
    :explanation "From core_test.cljc, polymorphic-upcast. The test expects the type (All [a1 b1] [[a1 :-> b1] b1 :-> a1])."
    :type-checks? false :diverges? false :fuel 10}

      {:name "reduce-test 115"
    :expr '(ann (reduce (fn [x y] x) 0 [1 2 3]) (Seq Int))
    :explanation "From core_test.cljc, reduce-test. The test expects the type (Seq Int)."
    :type-checks? false :diverges? false :fuel 20}

      {:name "check-test 116"
    :expr '(ann (comp (fn [x] x) (fn [x] x)) [Int :-> Int])
    :explanation "From core_test.cljc, check-test. The test expects the type [Int :-> Int]."
    :type-checks? true :diverges? false :fuel 50}

      {:name "check-test 117"
    :expr '(ann ((comp (fn [x] x) (fn [x] x)) 1) (Seq Int))
    :explanation "From core_test.cljc, check-test. The test expects the type (Seq Int)."
    :type-checks? false :diverges? false :fuel 50}

      {:name "kami89-3.1 118"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (P (P (P 1))))
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 50}

      {:name "kami89-3.5 119"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (P (fn [y] y)))
    :explanation "From core_test.cljc, kami89-3.5."
    :type-checks? true :diverges? false :fuel 20}

      {:name "banerjee-test 120"
    :expr '((fn [f] ((fn [x] (f (fn [u] u))) (f 0))) (fn [v] v))
    :explanation "From core_test.cljc, banerjee-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "kami89-3.1 121"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (P (P (P (P 1)))))
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 50}

      {:name "check-test 122"
    :expr '(ann (comp (fn [x] x) (fn [x] x)) [Int :-> (Seq Int)])
    :explanation "From core_test.cljc, check-test. The test expects the type [Int :-> (Seq Int)]."
    :type-checks? false :diverges? false :fuel 50}

      {:name "id-cast-test 123"
    :expr '(ann id (All [a b] [(Seq (I a b)) :-> (Seq (I b a))]))
    :explanation "From core_test.cljc, id-cast-test. The test expects the type (All [a b] [(Seq (I a b)) :-> (Seq (I b a))])."
    :type-checks? true :diverges? false :fuel 20}

      {:name "kami89-3.5 124"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (P (P (fn [y] y))))
    :explanation "From core_test.cljc, kami89-3.5."
    :type-checks? true :diverges? false :fuel 50}

      {:name "reduce-test 125"
    :expr '(reduce (ann (fn [x y] x) [Int Int :-> Int]) 0 [1 2 3])
    :explanation "From core_test.cljc, reduce-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "fancy-polymorphic-upcast 126"
    :expr '(ann comp (All [a] [[a :-> a] [a :-> a] :-> [a :-> a]]))
    :explanation "From core_test.cljc, fancy-polymorphic-upcast. The test expects the type (All [a] [[a :-> a] [a :-> a] :-> [a :-> a]])."
    :type-checks? true :diverges? false :fuel 50}

      {:name "polymorphic-upcast 127"
    :expr '(ann (comp (fn [x] x) (fn [x] x)) (All [a b] [a :-> b]))
    :explanation "From core_test.cljc, polymorphic-upcast. The test expects the type (All [a b] [a :-> b])."
    :type-checks? false :diverges? false :fuel 50}

      {:name "id-cast-test 128"
    :expr '(ann id (All [a b c] [(Seq (I a c)) :-> (Seq (I a b))]))
    :explanation "From core_test.cljc, id-cast-test. The test expects the type (All [a b c] [(Seq (I a c)) :-> (Seq (I a b))])."
    :type-checks? false :diverges? false :fuel 20}

      {:name "fancy-polymorphic-upcast 129"
    :expr '(ann (comp (fn [x] x) (fn [x] x)) (All [a1] [a1 :-> a1]))
    :explanation "From core_test.cljc, fancy-polymorphic-upcast. The test expects the type (All [a1] [a1 :-> a1])."
    :type-checks? true :diverges? false :fuel 100}

      {:name "kami89-3.4 130"
    :expr '(let [x0 1] (let [x1 ((fn [x] (fn [z] (z x x))) x0)] x1))
    :explanation "From core_test.cljc, kami89-3.4."
    :type-checks? true :diverges? false :fuel 50}

      {:name "kami89-3.1 131"
    :expr '((fn [x] (fn [z] (z x x))) ((fn [x] (fn [z] (z x x))) 1))
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 20}

      {:name "fancy-polymorphic-upcast 132"
    :expr '(ann comp (All [a b] [[b :-> a] [a :-> b] :-> [a :-> a]]))
    :explanation "From core_test.cljc, fancy-polymorphic-upcast. The test expects the type (All [a b] [[b :-> a] [a :-> b] :-> [a :-> a]])."
    :type-checks? true :diverges? false :fuel 50}

      {:name "kami89-3.5 133"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (P (P (P (fn [y] y)))))
    :explanation "From core_test.cljc, kami89-3.5."
    :type-checks? true :diverges? false :fuel 50}

      {:name "kami89-3.4 134"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (let [x0 (fn [x] x)] x0))
    :explanation "From core_test.cljc, kami89-3.4."
    :type-checks? true :diverges? false :fuel 20}

      {:name "fancy-polymorphic-upcast 135"
    :expr '(ann comp (All [c a b] [[b :-> c] [a :-> b] :-> [a :-> c]]))
    :explanation "From core_test.cljc, fancy-polymorphic-upcast. The test expects the type (All [c a b] [[b :-> c] [a :-> b] :-> [a :-> c]])."
    :type-checks? true :diverges? false :fuel 50}

      {:name "id-cast-test 136"
    :expr '(ann (fn [f] (f (fn [a] a))) [[[Int :-> Int] :-> Any] :-> Any])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [[[Int :-> Int] :-> Any] :-> Any]."
    :type-checks? true :diverges? false :fuel 20}

      {:name "id-cast-test 137"
    :expr '(ann (let [id (fn [a] (fn [b] b))] id) [Int :-> [Int :-> Int]])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [Int :-> [Int :-> Int]]."
    :type-checks? true :diverges? false :fuel 50}

      {:name "fancy-polymorphic-upcast 138"
    :expr '(ann (mapT inc) (All [r1] [[r1 Num :-> r1] :-> [r1 Int :-> r1]]))
    :explanation "From core_test.cljc, fancy-polymorphic-upcast. The test expects the type (All [r1] [[r1 Num :-> r1] :-> [r1 Int :-> r1]])."
    :type-checks? true :diverges? false :fuel 50}

      {:name "fancy-polymorphic-upcast 139"
    :expr '(ann (mapT inc) (All [r1] [[r1 Int :-> r1] :-> [r1 Int :-> r1]]))
    :explanation "From core_test.cljc, fancy-polymorphic-upcast. The test expects the type (All [r1] [[r1 Int :-> r1] :-> [r1 Int :-> r1]])."
    :type-checks? true :diverges? false :fuel 50}

      {:name "kami89-3.5 140"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (let [x1 (fn [x] (P x))] (x1 1)))
    :explanation "From core_test.cljc, kami89-3.5."
    :type-checks? true :diverges? false :fuel 50}

      {:name "fancy-polymorphic-upcast 141"
    :expr '(ann (mapT inc) (All [r1 r2] [[r1 Int :-> r1] :-> [r2 Int :-> r2]]))
    :explanation "From core_test.cljc, fancy-polymorphic-upcast. The test expects the type (All [r1 r2] [[r1 Int :-> r1] :-> [r2 Int :-> r2]])."
    :type-checks? false :diverges? false :fuel 50}

      {:name "fancy-polymorphic-upcast 142"
    :expr '(ann (mapT inc) (All [r1 r2] [[r1 Int :-> r1] :-> [r1 Int :-> r1]]))
    :explanation "From core_test.cljc, fancy-polymorphic-upcast. The test expects the type (All [r1 r2] [[r1 Int :-> r1] :-> [r1 Int :-> r1]])."
    :type-checks? true :diverges? false :fuel 50}

      {:name "fancy-polymorphic-upcast 143"
    :expr '(ann (mapT (fn [x] x)) (All [r1] [[r1 ? :-> r1] :-> [r1 Int :-> r1]]))
    :explanation "From core_test.cljc, fancy-polymorphic-upcast. The test expects the type (All [r1] [[r1 ? :-> r1] :-> [r1 Int :-> r1]])."
    :type-checks? true :diverges? false :fuel 100}

      {:name "fancy-polymorphic-upcast 144"
    :expr '(ann (mapT (fn [x] x)) (All [r1] [[r1 Int :-> r1] :-> [r1 Int :-> r1]]))
    :explanation "From core_test.cljc, fancy-polymorphic-upcast. The test expects the type (All [r1] [[r1 Int :-> r1] :-> [r1 Int :-> r1]])."
    :type-checks? true :diverges? false :fuel 100}

      {:name "id-cast-test 145"
    :expr '(ann (fn [x y] (fn [z] (z x y))) (All [a b c] [a b :-> [[a b :-> c] :-> c]]))
    :explanation "From core_test.cljc, id-cast-test. The test expects the type (All [a b c] [a b :-> [[a b :-> c] :-> c]])."
    :type-checks? true :diverges? false :fuel 20}

      {:name "kami89-3.4 146"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (let [x0 (fn [x] x)] (let [x1 (P x0)] x1)))
    :explanation "From core_test.cljc, kami89-3.4."
    :type-checks? true :diverges? false :fuel 50}

      {:name "reduce-test 147"
    :expr '(reduce (ann (fn [x y] x) (IFn [Int Int :-> Int] [Num Num :-> Num])) 0 [1 2 3])
    :explanation "From core_test.cljc, reduce-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "kami89-3.1 148"
    :expr '((fn [x] (fn [z] (z x x))) ((fn [x] (fn [z] (z x x))) ((fn [x] (fn [z] (z x x))) 1)))
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 50}

      {:name "reduce-test 149"
    :expr '(reduce (ann (fn [x y] x) (IFn [Int Int :-> Int] [Num Num :-> Num])) 0 [(ann 1 Num) 2 3])
    :explanation "From core_test.cljc, reduce-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "kami89-3.1 150"
    :expr '(let [comp (fn [f g] (fn [x] (f (g x))))] (let [P (fn [x] (fn [z] (z x x)))] (comp P P)))
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 50}

      {:name "kami89-3.4 151"
    :expr '(let [x0 1] (let [x1 ((fn [x] (fn [z] (z x x))) x0) x2 ((fn [x] (fn [z] (z x x))) x1)] x2))
    :explanation "From core_test.cljc, kami89-3.4."
    :type-checks? true :diverges? false :fuel 50}

      {:name "id-cast-test 152"
    :expr '(let [pair (ann (fn [x y] (fn [z] (z x y))) (All [a b c] [a b :-> [[a b :-> c] :-> c]]))] pair)
    :explanation "From core_test.cljc, id-cast-test."
    :type-checks? true :diverges? false :fuel 50}

      {:name "kami89-3.4 153"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (let [x0 (fn [x] x)] (let [x1 (P x0)] (let [x2 (P x1)] x2))))
    :explanation "From core_test.cljc, kami89-3.4."
    :type-checks? true :diverges? false :fuel 100}

      {:name "kami89-3.1 154"
    :expr '(let [comp (fn [f g] (fn [x] (f (g x))))] (let [P (fn [x] (fn [z] (z x x)))] (comp (comp P P) P)))
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 50}

      {:name "giannini-rocca-term 155"
    :expr '(let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))] ((fn [x] (fn [y] ((y (x I)) (x K)))) D))
    :explanation "From core_test.cljc, giannini-rocca-term."
    :type-checks? true :diverges? false :fuel 50}

      {:name "kami89-3.5 156"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (let [x1 (fn [x] (P x))] (let [x2 (fn [y] (x1 (x1 y)))] (x2 1))))
    :explanation "From core_test.cljc, kami89-3.5."
    :type-checks? true :diverges? false :fuel 100}

      {:name "kami89-3.1 157"
    :expr '(let [comp (fn [f g] (fn [x] (f (g x))))] (let [P (fn [x] (fn [z] (z x x)))] (comp (comp (comp P P) P) P)))
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 50}

      {:name "kami89-3.1 158"
    :expr '((fn [x] (fn [z] (z x x))) ((fn [x] (fn [z] (z x x))) ((fn [x] (fn [z] (z x x))) ((fn [x] (fn [z] (z x x))) 1))))
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 50}

      {:name "kami89-3.4 159"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (let [x0 (fn [x] x)] (let [x1 (P x0)] (let [x2 (P x1)] (let [x3 (P x2)] x3)))))
    :explanation "From core_test.cljc, kami89-3.4."
    :type-checks? true :diverges? false :fuel 100}

      {:name "kami89-3.1 160"
    :expr '(let [comp (fn [f g] (fn [x] (f (g x))))] (let [P (fn [x] (fn [z] (z x x)))] (comp (comp (comp (comp P P) P) P) P)))
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 100}

      {:name "giannini-rocca-term 161"
    :expr '(ann (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))] ((fn [x] (fn [y] ((y (x I)) (x K)))) D)) [Any :-> ?])
    :explanation "From core_test.cljc, giannini-rocca-term. The test expects the type [Any :-> ?]."
    :type-checks? false :diverges? false :fuel 100}

      {:name "kami89-3.4 162"
    :expr '(let [x0 1] (let [x1 ((fn [x] (fn [z] (z x x))) x0) x2 ((fn [x] (fn [z] (z x x))) x1) x3 ((fn [x] (fn [z] (z x x))) x2)] x3))
    :explanation "From core_test.cljc, kami89-3.4."
    :type-checks? true :diverges? false :fuel 100}

      {:name "giannini-rocca-term 163"
    :expr '(ann (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))] ((fn [x] (fn [y] ((y (x I)) (x K)))) D)) [[Any :-> Any] :-> ?])
    :explanation "From core_test.cljc, giannini-rocca-term. The test expects the type [[Any :-> Any] :-> ?]."
    :type-checks? false :diverges? false :fuel 100}

      {:name "giannini-rocca-term 164"
    :expr '(ann (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))] ((fn [x] (fn [y] ((y (x I)) (x K)))) D)) [[? :-> [? :-> ?]] :-> ?])
    :explanation "From core_test.cljc, giannini-rocca-term. The test expects the type [[? :-> [? :-> ?]] :-> ?]."
    :type-checks? true :diverges? false :fuel 100}

      {:name "kami89-3.5 165"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (let [x1 (fn [x] (P x))] (let [x2 (fn [y] (x1 (x1 y)))] (let [x3 (fn [y] (x2 (x2 y)))] (x3 1)))))
    :explanation "From core_test.cljc, kami89-3.5."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "kami89-3.4 166"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (let [x0 (fn [x] x)] (let [x1 (P x0)] (let [x2 (P x1)] (let [x3 (P x2)] (let [x4 (P x3)] x4))))))
    :explanation "From core_test.cljc, kami89-3.4."
    :type-checks? true :diverges? false :fuel 100}

      {:name "giannini-rocca-term 167"
    :expr '(ann (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))] ((fn [x] (fn [y] ((y (x I)) (x K)))) D)) [[? :-> [? :-> Int]] :-> ?])
    :explanation "From core_test.cljc, giannini-rocca-term. The test expects the type [[? :-> [? :-> Int]] :-> ?]."
    :type-checks? true :diverges? false :fuel 100}

      {:name "ycomb 168"
    :expr '(let [Y (fn [f] ((fn [g] (fn [x] (f (g g) x))) (fn [g] (fn [x] (f (g g) x)))))] (let [compute (Y (fn [f x] (+ 1 (f x))))] (compute 1)))
    :explanation "From core_test.cljc, ycomb."
    :type-checks? false :diverges? false :fuel "100+"}

      {:name "giannini-rocca-term 169"
    :expr '(let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))] (let [GR ((fn [x] (fn [y] ((y (x I)) (x K)))) D)] (GR (fn [_] (fn [_] 42)))))
    :explanation "From core_test.cljc, giannini-rocca-term."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "id-cast-test 170"
    :expr '(let [pair (ann (fn [x y] (fn [z] (z x y))) (All [a b c] [a b :-> [[a b :-> c] :-> c]])) fst (fn [p] (p (fn [x y] x)))] (fst (pair 1 2)))
    :explanation "From core_test.cljc, id-cast-test."
    :type-checks? true :diverges? false :fuel 100}

      {:name "id-cast-test 171"
    :expr '(let [pair (ann (fn [x y] (fn [z] (z x y))) (All [a b c] [a b :-> [[a b :-> c] :-> c]]))] (let [x1 (fn [y] (pair y y))] (x1 (fn [x] x))))
    :explanation "From core_test.cljc, id-cast-test."
    :type-checks? true :diverges? false :fuel 100}

      {:name "giannini-rocca-term 172"
    :expr '(ann (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))] ((fn [x] (fn [y] ((y (x I)) (x K)))) D)) [[Any :-> [Any :-> Any]] :-> ?])
    :explanation "From core_test.cljc, giannini-rocca-term. The test expects the type [[Any :-> [Any :-> Any]] :-> ?]."
    :type-checks? true :diverges? false :fuel 100}

      {:name "giannini-rocca-term 173"
    :expr '(ann (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))] ((fn [x] (fn [y] ((y (x I)) (x K)))) D)) [[Any :-> [Any :-> Int]] :-> ?])
    :explanation "From core_test.cljc, giannini-rocca-term. The test expects the type [[Any :-> [Any :-> Int]] :-> ?]."
    :type-checks? true :diverges? false :fuel 100}

      {:name "giannini-rocca-term 174"
    :expr '(ann (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))] ((fn [x] (fn [y] ((y (x I)) (x K)))) D)) [[Any :-> [Any :-> Int]] :-> Int])
    :explanation "From core_test.cljc, giannini-rocca-term. The test expects the type [[Any :-> [Any :-> Int]] :-> Int]."
    :type-checks? true :diverges? false :fuel 100}

      {:name "giannini-rocca-term 175"
    :expr '(ann (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))] ((fn [x] (fn [y] ((y (x I)) (x K)))) D)) (All [a] [[? :-> [? :-> a]] :-> ?]))
    :explanation "From core_test.cljc, giannini-rocca-term. The test expects the type (All [a] [[? :-> [? :-> a]] :-> ?])."
    :type-checks? true :diverges? false :fuel 100}

      {:name "kami89-3.1 176"
    :expr '((fn [x] (fn [z] (z x x))) ((fn [x] (fn [z] (z x x))) ((fn [x] (fn [z] (z x x))) ((fn [x] (fn [z] (z x x))) ((fn [x] (fn [z] (z x x))) 1)))))
    :explanation "From core_test.cljc, kami89-3.1."
    :type-checks? true :diverges? false :fuel 50}

      {:name "giannini-rocca-term 177"
    :expr '(ann (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))] ((fn [x] (fn [y] ((y (x I)) (x K)))) D)) [[[Int :-> Int] :-> [Any :-> Int]] :-> Int])
    :explanation "From core_test.cljc, giannini-rocca-term. The test expects the type [[[Int :-> Int] :-> [Any :-> Int]] :-> Int]."
    :type-checks? true :diverges? false :fuel 100}

      {:name "giannini-rocca-term 178"
    :expr '(ann (fn [i] ((let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))] ((fn [x] (fn [y] ((y (x I)) (x K)))) D)) (fn [_] (fn [_] i)))) (All [a] [a :-> a]))
    :explanation "From core_test.cljc, giannini-rocca-term. The test expects the type (All [a] [a :-> a])."
    :type-checks? true :diverges? false :fuel 100}

      {:name "kami89-3.4 179"
    :expr '(let [x0 1] (let [x1 ((fn [x] (fn [z] (z x x))) x0) x2 ((fn [x] (fn [z] (z x x))) x1) x3 ((fn [x] (fn [z] (z x x))) x2) x4 ((fn [x] (fn [z] (z x x))) x3)] x4))
    :explanation "From core_test.cljc, kami89-3.4."
    :type-checks? true :diverges? false :fuel 100}

      {:name "id-cast-test 180"
    :expr '(ann ((let [pair (fn [x] (fn [sel] ((sel x) x)))] (let [p1 (fn [x] (pair x)) zero (fn [x] x)] (fn [sel] ((p1 zero) sel)))) (fn [fst] (fn [snd] fst))) [Int :-> Int])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [Int :-> Int]."
    :type-checks? true :diverges? false :fuel 100}

      {:name "kami89-3.5 181"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (let [x1 (fn [x] (P x))] (let [x2 (fn [y] (x1 (x1 y)))] (let [x3 (fn [y] (x2 (x2 y)))] (let [x4 (fn [y] (x3 (x3 y)))] (x4 1))))))
    :explanation "From core_test.cljc, kami89-3.5."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "id-cast-test 182"
    :expr '(ann (let [pair (fn [x] (fn [y] (fn [z] ((z x) y))))] (let [x1 (fn [y] ((pair y) y))] (x1 (fn [y] y)))) [[[Int :-> Int] :-> [[Int :-> Int] :-> [Int :-> Int]]] :-> [Int :-> Int]])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [[[Int :-> Int] :-> [[Int :-> Int] :-> [Int :-> Int]]] :-> [Int :-> Int]]."
    :type-checks? true :diverges? false :fuel 100}

      {:name "id-cast-test 183"
    :expr '(ann (let [pair (fn [x y] (fn [z] (z x y))) fst (fn [p] (p (fn [x y] x))) snd (fn [p] (p (fn [x y] y)))] (let [x1 (fn* [%1#] (pair %1# %1#))] (x1 1))) [[Int Int :-> Any] :-> Any])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [[Int Int :-> Any] :-> Any]."
    :type-checks? true :diverges? false :fuel 100}

      {:name "giannini-rocca-term 184"
    :expr '(ann (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))] ((fn [x] (fn [y] ((y (x I)) (x K)))) D)) [[[Int :-> Int] :-> [[Any :-> [Int :-> [Int :-> Int]]] :-> Int]] :-> Int])
    :explanation "From core_test.cljc, giannini-rocca-term. The test expects the type [[[Int :-> Int] :-> [[Any :-> [Int :-> [Int :-> Int]]] :-> Int]] :-> Int]."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "giannini-rocca-term 185"
    :expr '(let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))] (let [GR ((fn [x] (fn [y] ((y (x I)) (x K)))) D)] (GR (fn [f] (fn [g] (let [g1 (g 1)] (let [g2 (g1 1)] (inc (g2 (inc (f 1)))))))))))
    :explanation "From core_test.cljc, giannini-rocca-term."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "id-cast-test 186"
    :expr '(ann (let [pair (fn [x] (fn [sel] ((sel x) x)))] (let [p1 (fn [x] (pair x)) zero (fn [x] x)] (fn [sel] ((p1 zero) sel)))) [[[Int :-> Int] :-> [[Int :-> Int] :-> [Int :-> Int]]] :-> [Int :-> Int]])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [[[Int :-> Int] :-> [[Int :-> Int] :-> [Int :-> Int]]] :-> [Int :-> Int]]."
    :type-checks? true :diverges? false :fuel 100}

      {:name "id-cast-test 187"
    :expr '(ann (let [pair (fn [x y] (fn [z] (z x y)))] (let [x1 (fn* [%1#] (pair %1# %1#))] (let [x2 (fn* [%1#] (x1 (x1 %1#)))] (let [x3 (fn* [%1#] (x2 (x2 %1#)))] (let [x4 (fn* [%1#] (x3 (x3 %1#)))] (x4 1)))))) Any)
    :explanation "From core_test.cljc, id-cast-test. The test expects the type Any."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "id-cast-test 188"
    :expr '(ann ((let [pair (fn [x] (fn [sel] ((sel x) x)))] (let [p1 (fn [x] (pair x))] (let [p2 (fn [x] (p1 (p1 x)))] (let [zero (fn [x] x)] (fn [sel] ((p2 zero) sel)))))) (fn [x] (fn [x] (fn [i] i)))) [Int :-> Int])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [Int :-> Int]."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "id-cast-test 189"
    :expr '(ann ((let [pair (fn [x] (fn [f] ((f x) x)))] (let [f1 (fn [x] (pair x))] (let [f2 (fn [x] (f1 (f1 x)))] (fn [z] ((f2 (fn [x] x)) z))))) (fn [x] (fn [y] (fn [x'] (fn [y'] (fn [i] i)))))) [Int :-> [Int :-> [Int :-> Int]]])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [Int :-> [Int :-> [Int :-> Int]]]."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "id-cast-test 190"
    :expr '(ann (let [pair (fn [x y] (fn [z] (z x y))) fst (fn [p] (p (fn [x y] x))) snd (fn [p] (p (fn [x y] y)))] (let [x1 (fn* [%1#] (pair %1# %1#))] (let [x2 (fn* [%1#] (x1 (x1 %1#)))] (x2 1)))) [[[[Int Int :-> Any] :-> Any] [[Int Int :-> Any] :-> Any] :-> Any] :-> Any])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [[[[Int Int :-> Any] :-> Any] [[Int Int :-> Any] :-> Any] :-> Any] :-> Any]."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "id-cast-test 191"
    :expr '((let [pair (fn [f] (fn [x] ((f x) x)))] (let [f1 (fn [x] (pair x))] (let [f2 (fn [x] (f1 (f1 x)))] (let [f3 (fn [x] (f2 (f2 x)))] (let [f4 (fn [x] (f3 (f3 x)))] (fn [z] ((f4 (fn [x] x)) z))))))) (fn [x] (fn [y] (fn [x'] (fn [y'] (fn [x] (fn [y] (fn [x'] (fn [y'] 1)))))))))
    :explanation "From core_test.cljc, id-cast-test."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "id-cast-test 192"
    :expr '((let [pair (fn [x] (fn [f] ((f x) x)))] (let [f1 (fn [x] (pair x))] (let [f2 (fn [x] (f1 (f1 x)))] (let [f3 (fn [x] (f2 (f2 x)))] (let [f4 (fn [x] (f3 (f3 x)))] (fn [z] ((f4 (fn [x] x)) z))))))) (fn [x] (fn [y] (fn [x'] (fn [y'] (fn [x] (fn [y] (fn [x'] (fn [y'] (fn [i] i))))))))))
    :explanation "From core_test.cljc, id-cast-test."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "id-cast-test 193"
    :expr '(ann ((let [pair (fn [x] (fn [f] ((f x) x)))] (let [f1 (fn [x] (pair x))] (let [f2 (fn [x] (f1 (f1 x)))] (let [f3 (fn [x] (f2 (f2 x)))] (fn [z] ((f3 (fn [x] x)) z)))))) (fn [x'] (fn [y'] (fn [x] (fn [y] (fn [x'] (fn [y'] (fn [i] i)))))))) [Int :-> [Int :-> [Int :-> [Int :-> [Int :-> Int]]]]])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [Int :-> [Int :-> [Int :-> [Int :-> [Int :-> Int]]]]]."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "id-cast-test 194"
    :expr '(let [pair (ann (fn [x y] (fn [z] (z x y))) (All [a b c] [a b :-> [[a b :-> c] :-> c]])) fst (fn [p] (p (fn [x y] x))) snd (fn [p] (p (fn [x y] y)))] (let [x1 (fn* [%1#] (pair %1# %1#))] (let [x2 (fn* [%1#] (x1 (x1 %1#)))] (let [x3 (fn* [%1#] (x2 (x2 %1#)))] (let [x4 (fn* [%1#] (x3 (x3 %1#)))] (fst (fst (fst (fst (fst (fst (fst (fst (x4 1))))))))))))))
    :explanation "From core_test.cljc, id-cast-test."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "id-cast-test 195"
    :expr '(ann ((let [pair (fn [x] (fn [f] ((f x) x)))] (let [f1 (fn [x] (pair x))] (let [f2 (fn [x] (f1 (f1 x)))] (let [f3 (fn [x] (f2 (f2 x)))] (let [f4 (fn [x] (f3 (f3 x)))] (fn [z] ((f4 (fn [x] x)) z))))))) (fn [x] (fn [y] (fn [x'] (fn [y'] (fn [x] (fn [y] (fn [x'] (fn [y'] (fn [i] i)))))))))) [Int :-> [Int :-> [Int :-> [Int :-> [Int :-> [Int :-> [Int :-> Int]]]]]]])
    :explanation "From core_test.cljc, id-cast-test. The test expects the type [Int :-> [Int :-> [Int :-> [Int :-> [Int :-> [Int :-> [Int :-> Int]]]]]]]."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "id-cast-test 196"
    :expr '(ann (let [pair (fn [x y] (fn [z] (z x y))) fst (fn [p] (p (fn [x y] x))) snd (fn [p] (p (fn [x y] y)))] (let [x1 (fn* [%1#] (pair %1# %1#))] (let [x2 (fn* [%1#] (x1 (x1 %1#)))] (let [x3 (fn* [%1#] (x2 (x2 %1#)))] (let [x4 (fn* [%1#] (x3 (x3 %1#)))] (let [x5 (fn* [%1#] (x4 (x4 %1#)))] (let [x6 (fn* [%1#] (x5 (x5 %1#)))] (let [x7 (fn* [%1#] (x6 (x6 %1#)))] (let [x8 (fn* [%1#] (x7 (x7 %1#)))] (let [x9 (fn* [%1#] (x8 (x8 %1#)))] (let [x10 (fn* [%1#] (x9 (x9 %1#)))] (x6 1)))))))))))) Any)
    :explanation "From core_test.cljc, id-cast-test. The test expects the type Any."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "id-cast-test 197"
    :expr '(ann (let [pair (fn [x y] (fn [z] (z x y))) fst (fn [p] (p (fn [x y] x))) snd (fn [p] (p (fn [x y] y)))] (let [x1 (fn* [%1#] (pair %1# %1#))] (let [x2 (fn* [%1#] (x1 (x1 %1#)))] (let [x3 (fn* [%1#] (x2 (x2 %1#)))] (let [x4 (fn* [%1#] (x3 (x3 %1#)))] (let [x5 (fn* [%1#] (x4 (x4 %1#)))] (let [x6 (fn* [%1#] (x5 (x5 %1#)))] (let [x7 (fn* [%1#] (x6 (x6 %1#)))] (let [x8 (fn* [%1#] (x7 (x7 %1#)))] (let [x9 (fn* [%1#] (x8 (x8 %1#)))] (let [x10 (fn* [%1#] (x9 (x9 %1#)))] (x8 1)))))))))))) Any)
    :explanation "From core_test.cljc, id-cast-test. The test expects the type Any."
    :type-checks? false :diverges? false :fuel "100+"}

      {:name "id-cast-test 198"
    :expr '(ann (let [pair (fn [x y] (fn [z] (z x y))) fst (fn [p] (p (fn [x y] x))) snd (fn [p] (p (fn [x y] y)))] (let [x1 (fn* [%1#] (pair %1# %1#))] (let [x2 (fn* [%1#] (x1 (x1 %1#)))] (let [x3 (fn* [%1#] (x2 (x2 %1#)))] (let [x4 (fn* [%1#] (x3 (x3 %1#)))] (let [x5 (fn* [%1#] (x4 (x4 %1#)))] (let [x6 (fn* [%1#] (x5 (x5 %1#)))] (let [x7 (fn* [%1#] (x6 (x6 %1#)))] (let [x8 (fn* [%1#] (x7 (x7 %1#)))] (let [x9 (fn* [%1#] (x8 (x8 %1#)))] (let [x10 (fn* [%1#] (x9 (x9 %1#)))] (x5 1)))))))))))) Any)
    :explanation "From core_test.cljc, id-cast-test. The test expects the type Any."
    :type-checks? true :diverges? false :fuel "100+"}

      {:name "id-cast-test 199"
    :expr '(ann (let [pair (fn [x y] (fn [z] (z x y))) fst (fn [p] (p (fn [x y] x))) snd (fn [p] (p (fn [x y] y)))] (let [x1 (fn* [%1#] (pair %1# %1#))] (let [x2 (fn* [%1#] (x1 (x1 %1#)))] (let [x3 (fn* [%1#] (x2 (x2 %1#)))] (let [x4 (fn* [%1#] (x3 (x3 %1#)))] (let [x5 (fn* [%1#] (x4 (x4 %1#)))] (let [x6 (fn* [%1#] (x5 (x5 %1#)))] (let [x7 (fn* [%1#] (x6 (x6 %1#)))] (let [x8 (fn* [%1#] (x7 (x7 %1#)))] (let [x9 (fn* [%1#] (x8 (x8 %1#)))] (let [x10 (fn* [%1#] (x9 (x9 %1#)))] (x10 1)))))))))))) Any)
    :explanation "From core_test.cljc, id-cast-test. The test expects the type Any."
    :type-checks? false :diverges? false :fuel "100+"}])
