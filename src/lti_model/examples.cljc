(ns lti-model.examples
  "Ready-made expressions for the language, taken from its test suite
   (test/lti_model/core_test.cljc). Each entry is a map:

     :expr          the expression, as a form
     :name          the test it comes from, and its line in that file
     :explanation   what the expression is testing, and why its outcome matters.
                    Where the test gave an expected type P, the expression is written
                    (ann e P), so the checker checks it against P
     :type-checks?  whether the checker accepts it
     :diverges?     whether it ran out of fuel even at 100000 (so it probably loops);
                    only true for entries that type check
     :fuel          about how much fuel checking and running it needs: a number, or the
                    string \"100+\" when it needs more than 100

   Entries are ordered by the size of their expression, smallest first.")

(def examples
  [{:name "check-test L93"
    :expr '1
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it."
    :type-checks? true :diverges? false :fuel 5}

   {:name "check-test L95"
    :expr '[1 2]
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it."
    :type-checks? true :diverges? false :fuel 10}

   {:name "check-test L138"
    :expr '(id 1)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. Note in the test: ?, {} |-w app => (All [a
                 b] [[a :-> b] a :-> b]) ?, {} |-w (fn [x] [1 2]) => (Closure {} (fn
                 [x] [1 2])) ?, {} |-w 1 => Int {} |-{a,b} (Closure {} (fn [x] [1 2]))
                 <: [a :-> b] => {} |-{a,b} Int <: a => {Int <: a <: Any} {} |-{a,b} b
                 <: Any => {Nothing <: b <: Any} -------------------------------------
                 ?, {} |-w (app (fn [x] [1 2]) 1) => ?"
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L120"
    :expr '(+ 1 2)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. Note in the test: again: sort of weird but I
                 don't think this is unsound, because you need to provide an [Int ->
                 Nothing] function to invoke it"
    :type-checks? true :diverges? false :fuel 20}

   {:name "eval-test L240"
    :expr '(inc 1)
    :explanation "Evaluation of checked forms: the value the form computes. These agree
                 with the types the checker gives the same forms."
    :type-checks? true :diverges? false :fuel 10}

   {:name "eval-test L241"
    :expr '(+ 1 1)
    :explanation "Evaluation of checked forms: the value the form computes. These agree
                 with the types the checker gives the same forms."
    :type-checks? true :diverges? false :fuel 20}

   {:name "overload-first-order L1793"
    :expr '(+' 1 2)
    :explanation "Overloaded arithmetic: +' accepts Int or Num. Integers give Int,
                 Num-annotated arguments give Num, and + (Int only) rejects Num
                 arguments."
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L143"
    :expr '(app id 1)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. Note in the test: ?, {} |-w app => (All [a
                 b] [[a :-> b] a :-> b]) ?, {} |-w (fn [x] [1 2]) => (Closure {} (fn
                 [x] [1 2])) ?, {} |-w 1 => Int {} |-{a,b} (Closure {} (fn [x] [1 2]))
                 <: [a :-> b] => {} |-{a,b} Int <: a => {Int <: a <: Any} {} |-{a,b} b
                 <: Any => {Nothing <: b <: Any} -------------------------------------
                 ?, {} |-w (app (fn [x] [1 2]) 1) => ?"
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L217"
    :expr '(mapT inc)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. Note in the test: Transducers"
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L91"
    :expr '(ann 1 Int)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type Int."
    :type-checks? true :diverges? false :fuel 10}

   {:name "check-test L222"
    :expr '(mapT inc')
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. Note in the test: Transducers"
    :type-checks? true :diverges? false :fuel 20}

   {:name "overload-higher-order L1827"
    :expr '(app0 inc')
    :explanation "Overloaded functions passed as arguments: the overload is resolved
                 from the expected function type at each use."
    :type-checks? true :diverges? false :fuel 20}

   {:name "reserved-symbol-test L230"
    :expr '(fn [fn] fn)
    :explanation "Reserved names (let, fn, fn*, ann) cannot be bound as variables. These
                 fail to check: the checker refuses to shadow the special forms."
    :type-checks? false :diverges? false :fuel 1}

   {:name "reduce-test L1000"
    :expr '(appid id 0)
    :explanation "Higher-order polymorphic functions (reduce, appid) applied to other
                 functions. These are checked with no expected type, so the checker
                 infers the result."
    :type-checks? true :diverges? false :fuel 20}

   {:name "overload-higher-order L1818"
    :expr '(app inc' 1)
    :explanation "Overloaded functions passed as arguments: the overload is resolved
                 from the expected function type at each use."
    :type-checks? true :diverges? false :fuel 20}

   {:name "overload-higher-order L1829"
    :expr '(app2 +' 1 2)
    :explanation "Overloaded functions passed as arguments: the overload is resolved
                 from the expected function type at each use."
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L100"
    :expr '(fn [x] [1 2])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it."
    :type-checks? true :diverges? false :fuel 5}

   {:name "check-test L154"
    :expr '(comp inc inc)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it."
    :type-checks? true :diverges? false :fuel 20}

   {:name "reserved-symbol-test L229"
    :expr '(fn [let] let)
    :explanation "Reserved names (let, fn, fn*, ann) cannot be bound as variables. These
                 fail to check: the checker refuses to shadow the special forms."
    :type-checks? false :diverges? false :fuel 1}

   {:name "reserved-symbol-test L231"
    :expr '(fn [fn*] fn*)
    :explanation "Reserved names (let, fn, fn*, ann) cannot be bound as variables. These
                 fail to check: the checker refuses to shadow the special forms."
    :type-checks? false :diverges? false :fuel 1}

   {:name "reserved-symbol-test L232"
    :expr '(fn [ann] ann)
    :explanation "Reserved names (let, fn, fn*, ann) cannot be bound as variables. These
                 fail to check: the checker refuses to shadow the special forms."
    :type-checks? false :diverges? false :fuel 1}

   {:name "check-test L96"
    :expr '(ann [1 2] Int)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type Int."
    :type-checks? false :diverges? false :fuel 10}

   {:name "reserved-symbol-test L234"
    :expr '(let [fn 1] fn)
    :explanation "Reserved names (let, fn, fn*, ann) cannot be bound as variables. These
                 fail to check: the checker refuses to shadow the special forms."
    :type-checks? false :diverges? false :fuel 5}

   {:name "check-test L121"
    :expr '(+ (fn [x] 1) 2)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. Note in the test: again: sort of weird but I
                 don't think this is unsound, because you need to provide an [Int ->
                 Nothing] function to invoke it"
    :type-checks? false :diverges? false :fuel 10}

   {:name "check-test L140"
    :expr '(ann (id 1) Int)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type Int. Note in the
                 test: ?, {} |-w app => (All [a b] [[a :-> b] a :-> b]) ?, {} |-w (fn
                 [x] [1 2]) => (Closure {} (fn [x] [1 2])) ?, {} |-w 1 => Int {}
                 |-{a,b} (Closure {} (fn [x] [1 2])) <: [a :-> b] => {} |-{a,b} Int <:
                 a => {Int <: a <: Any} {} |-{a,b} b <: Any => {Nothing <: b <: Any}
                 ------------------------------------- ?, {} |-w (app (fn [x] [1 2]) 1)
                 => ?"
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L160"
    :expr '(app0 (fn [x] x))
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it."
    :type-checks? true :diverges? false :fuel 20}

   {:name "reserved-symbol-test L233"
    :expr '(let [let 1] let)
    :explanation "Reserved names (let, fn, fn*, ann) cannot be bound as variables. These
                 fail to check: the checker refuses to shadow the special forms."
    :type-checks? false :diverges? false :fuel 5}

   {:name "reserved-symbol-test L235"
    :expr '(let [fn* 1] fn*)
    :explanation "Reserved names (let, fn, fn*, ann) cannot be bound as variables. These
                 fail to check: the checker refuses to shadow the special forms."
    :type-checks? false :diverges? false :fuel 5}

   {:name "reserved-symbol-test L236"
    :expr '(let [ann 1] ann)
    :explanation "Reserved names (let, fn, fn*, ann) cannot be bound as variables. These
                 fail to check: the checker refuses to shadow the special forms."
    :type-checks? false :diverges? false :fuel 5}

   {:name "fancy-polymorphic-upcast L937"
    :expr '(mapT (fn [x] x))
    :explanation "Polymorphic functions annotated with more general types: an upcast
                 (All ...) must still be a valid instantiation of the function's
                 inferred type. Sound upcasts check, unsound ones are rejected. Note in
                 the test: like annotating (Transducer Int Int)"
    :type-checks? true :diverges? false :fuel 20}

   {:name "overload-first-order L1795"
    :expr '(ann (+ 1 2) Num)
    :explanation "Overloaded arithmetic: +' accepts Int or Num. Integers give Int,
                 Num-annotated arguments give Num, and + (Int only) rejects Num
                 arguments. The test expects the type Num."
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L118"
    :expr '((fn [x] [1 2]) 1)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. Note in the test: again: sort of weird but I
                 don't think this is unsound, because you need to provide an [Int ->
                 Nothing] function to invoke it"
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L148"
    :expr '(app (fn [x] x) 1)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it."
    :type-checks? true :diverges? false :fuel 20}

   {:name "overload-first-order L1802"
    :expr '(+' (ann 1 Num) 2)
    :explanation "Overloaded arithmetic: +' accepts Int or Num. Integers give Int,
                 Num-annotated arguments give Num, and + (Int only) rejects Num
                 arguments."
    :type-checks? true :diverges? false :fuel 20}

   {:name "overload-first-order L1805"
    :expr '(+' 1 (ann 2 Num))
    :explanation "Overloaded arithmetic: +' accepts Int or Num. Integers give Int,
                 Num-annotated arguments give Num, and + (Int only) rejects Num
                 arguments."
    :type-checks? true :diverges? false :fuel 20}

   {:name "overload-first-order L1808"
    :expr '(ann (+' 1 2) Num)
    :explanation "Overloaded arithmetic: +' accepts Int or Num. Integers give Int,
                 Num-annotated arguments give Num, and + (Int only) rejects Num
                 arguments. The test expects the type Num."
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L98"
    :expr '(ann [1 2] (Seq ?))
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type (Seq ?)."
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L145"
    :expr '(ann (app id 1) Int)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type Int. Note in the
                 test: ?, {} |-w app => (All [a b] [[a :-> b] a :-> b]) ?, {} |-w (fn
                 [x] [1 2]) => (Closure {} (fn [x] [1 2])) ?, {} |-w 1 => Int {}
                 |-{a,b} (Closure {} (fn [x] [1 2])) <: [a :-> b] => {} |-{a,b} Int <:
                 a => {Int <: a <: Any} {} |-{a,b} b <: Any => {Nothing <: b <: Any}
                 ------------------------------------- ?, {} |-w (app (fn [x] [1 2]) 1)
                 => ?"
    :type-checks? true :diverges? false :fuel 50}

   {:name "check-test L134"
    :expr '(app (fn [x] [1 2]) 1)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. Note in the test: ?, {} |-w app => (All [a
                 b] [[a :-> b] a :-> b]) ?, {} |-w (fn [x] [1 2]) => (Closure {} (fn
                 [x] [1 2])) ?, {} |-w 1 => Int {} |-{a,b} (Closure {} (fn [x] [1 2]))
                 <: [a :-> b] => {} |-{a,b} Int <: a => {Int <: a <: Any} {} |-{a,b} b
                 <: Any => {Nothing <: b <: Any} -------------------------------------
                 ?, {} |-w (app (fn [x] [1 2]) 1) => ?"
    :type-checks? true :diverges? false :fuel 50}

   {:name "check-test L141"
    :expr '(ann (id 1) (Seq Int))
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type (Seq Int). Note in
                 the test: ?, {} |-w app => (All [a b] [[a :-> b] a :-> b]) ?, {} |-w
                 (fn [x] [1 2]) => (Closure {} (fn [x] [1 2])) ?, {} |-w 1 => Int {}
                 |-{a,b} (Closure {} (fn [x] [1 2])) <: [a :-> b] => {} |-{a,b} Int <:
                 a => {Int <: a <: Any} {} |-{a,b} b <: Any => {Nothing <: b <: Any}
                 ------------------------------------- ?, {} |-w (app (fn [x] [1 2]) 1)
                 => ?"
    :type-checks? false :diverges? false :fuel 10}

   {:name "id-cast-test L264"
    :expr '(ann id [Any :-> Any])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [Any :-> Any]."
    :type-checks? true :diverges? false :fuel 20}

   {:name "overload-higher-order L1820"
    :expr '(app inc' (ann 1 Num))
    :explanation "Overloaded functions passed as arguments: the overload is resolved
                 from the expected function type at each use."
    :type-checks? true :diverges? false :fuel 50}

   {:name "overload-higher-order L1831"
    :expr '(app2 +' 1 (ann 2 Num))
    :explanation "Overloaded functions passed as arguments: the overload is resolved
                 from the expected function type at each use."
    :type-checks? true :diverges? false :fuel 50}

   {:name "check-test L124"
    :expr '(ann ((fn [x] x) 2) Int)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type Int."
    :type-checks? true :diverges? false :fuel 20}

   {:name "kami89-3.1 L1152"
    :expr '(fn [x] (fn [z] (z x x)))
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 5}

   {:name "overload-higher-order L1814"
    :expr '(app (fn [x] (+' 1 x)) 2)
    :explanation "Overloaded functions passed as arguments: the overload is resolved
                 from the expected function type at each use."
    :type-checks? true :diverges? false :fuel 50}

   {:name "check-test L122"
    :expr '(ann ((fn [x] [x]) 2) Int)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type Int. Note in the
                 test: again: sort of weird but I don't think this is unsound, because
                 you need to provide an [Int -> Nothing] function to invoke it"
    :type-checks? false :diverges? false :fuel 20}

   {:name "check-test L146"
    :expr '(ann (app id 1) (Seq Int))
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type (Seq Int). Note in
                 the test: ?, {} |-w app => (All [a b] [[a :-> b] a :-> b]) ?, {} |-w
                 (fn [x] [1 2]) => (Closure {} (fn [x] [1 2])) ?, {} |-w 1 => Int {}
                 |-{a,b} (Closure {} (fn [x] [1 2])) <: [a :-> b] => {} |-{a,b} Int <:
                 a => {Int <: a <: Any} {} |-{a,b} b <: Any => {Nothing <: b <: Any}
                 ------------------------------------- ?, {} |-w (app (fn [x] [1 2]) 1)
                 => ?"
    :type-checks? false :diverges? false :fuel 20}

   {:name "id-cast-test L260"
    :expr '(ann id [Nothing :-> Any])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [Nothing :-> Any]."
    :type-checks? true :diverges? false :fuel 20}

   {:name "id-cast-test L266"
    :expr '(ann id [Any :-> Nothing])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [Any :-> Nothing]."
    :type-checks? false :diverges? false :fuel 10}

   {:name "id-cast-test L268"
    :expr '(ann id [Int :-> Nothing])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [Int :-> Nothing]."
    :type-checks? false :diverges? false :fuel 10}

   {:name "id-cast-test L270"
    :expr '(ann id [Nothing :-> Int])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [Nothing :-> Int]."
    :type-checks? true :diverges? false :fuel 20}

   {:name "id-cast-test L303"
    :expr '(let [f (fn [x] x)] (f 1))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever."
    :type-checks? true :diverges? false :fuel 50}

   {:name "id-cast-test L341"
    :expr '(let [f (fn [f] f)] (f f))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. Note in the
                 test: smallest case of recursive function type"
    :type-checks? true :diverges? false :fuel 50}

   {:name "overload-first-order L1796"
    :expr '(+ (ann 1 Num) (ann 2 Num))
    :explanation "Overloaded arithmetic: +' accepts Int or Num. Integers give Int,
                 Num-annotated arguments give Num, and + (Int only) rejects Num
                 arguments."
    :type-checks? false :diverges? false :fuel 20}

   {:name "check-test L104"
    :expr '(ann (fn [x] 1) [? :-> Int])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [? :-> Int]. Note
                 in the test: FIXME perhaps could be more helpful? need a Nothing to
                 invoke this..."
    :type-checks? true :diverges? false :fuel 10}

   {:name "check-test L150"
    :expr '(ann (app (fn [x] x) 1) Int)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type Int."
    :type-checks? true :diverges? false :fuel 50}

   {:name "check-test L173"
    :expr '(comp (fn [x] x) (fn [x] x))
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it."
    :type-checks? true :diverges? false :fuel 50}

   {:name "overload-first-order L1799"
    :expr '(+' (ann 1 Num) (ann 2 Num))
    :explanation "Overloaded arithmetic: +' accepts Int or Num. Integers give Int,
                 Num-annotated arguments give Num, and + (Int only) rejects Num
                 arguments."
    :type-checks? true :diverges? false :fuel 50}

   {:name "kami89-3.1 L1187"
    :expr '((fn [x] (fn [z] (z x x))) 1)
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L111"
    :expr '(ann (fn [x] x) [Int :-> Int])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [Int :-> Int].
                 Note in the test: again: sort of weird but I don't think this is
                 unsound, because you need to provide an [Int -> Nothing] function to
                 invoke it"
    :type-checks? true :diverges? false :fuel 10}

   {:name "id-cast-test L262"
    :expr '(ann id [Nothing :-> Nothing])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [Nothing :-> Nothing]."
    :type-checks? true :diverges? false :fuel 20}

   {:name "id-cast-test L308"
    :expr '(let [f (fn [x] x)] ((f f) 1))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. Note in the
                 test: recursive function type"
    :type-checks? true :diverges? false :fuel 50}

   {:name "self-application L1066"
    :expr '(let [f (fn [f] (f f))] (f f))
    :explanation "Unannotated self-application, (f f). The checker hits its checking
                 limit: it cannot type this without a recursive type."
    :type-checks? false :diverges? false :fuel "100+"}

   {:name "reduce-test L1033"
    :expr '(reduce (fn [x y] x) 0 [1 2 3])
    :explanation "Higher-order polymorphic functions (reduce, appid) applied to other
                 functions. These are checked with no expected type, so the checker
                 infers the result."
    :type-checks? true :diverges? false :fuel 50}

   {:name "self-application L1064"
    :expr '((fn [f] (f f)) (fn [f] (f f)))
    :explanation "Unannotated self-application, (f f). The checker hits its checking
                 limit: it cannot type this without a recursive type."
    :type-checks? false :diverges? false :fuel "100+"}

   {:name "check-test L113"
    :expr '(ann (fn [x] [1 2]) [? :-> Int])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [? :-> Int]. Note
                 in the test: again: sort of weird but I don't think this is unsound,
                 because you need to provide an [Int -> Nothing] function to invoke it"
    :type-checks? false :diverges? false :fuel 10}

   {:name "check-test L183"
    :expr '(comp (fn [x] x) (fn [x] (x x)))
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it."
    :type-checks? true :diverges? false :fuel 50}

   {:name "check-test L190"
    :expr '((comp (fn [x] x) (fn [x] x)) 1)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it."
    :type-checks? true :diverges? false :fuel 50}

   {:name "id-cast-test L258"
    :expr '(ann id (All [a b c] [a :-> a]))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type (All [a b c] [a :-> a])."
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L112"
    :expr '(ann (fn [x] x) [Int :-> Nothing])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [Int :-> Nothing].
                 Note in the test: again: sort of weird but I don't think this is
                 unsound, because you need to provide an [Int -> Nothing] function to
                 invoke it"
    :type-checks? false :diverges? false :fuel 5}

   {:name "check-test L116"
    :expr '(ann (fn [x] [1 2]) [Int :-> Int])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [Int :-> Int].
                 Note in the test: again: sort of weird but I don't think this is
                 unsound, because you need to provide an [Int -> Nothing] function to
                 invoke it"
    :type-checks? false :diverges? false :fuel 10}

   {:name "check-test L151"
    :expr '(ann (app (fn [x] x) 1) (Seq Int))
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type (Seq Int)."
    :type-checks? false :diverges? false :fuel 20}

   {:name "check-test L156"
    :expr '(ann (comp inc inc) [Int :-> Int])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [Int :-> Int]."
    :type-checks? true :diverges? false :fuel 50}

   {:name "eval-test L243"
    :expr '((ann (fn [x] x) [Any :-> Any]) 1)
    :explanation "Evaluation of checked forms: the value the form computes. These agree
                 with the types the checker gives the same forms."
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L168"
    :expr '(ann (app0 (fn [x] x)) [Int :-> ?])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [Int :-> ?]."
    :type-checks? true :diverges? false :fuel 50}

   {:name "overload-higher-order L1816"
    :expr '(app (fn [x] (+' 1 x)) (ann 2 Num))
    :explanation "Overloaded functions passed as arguments: the overload is resolved
                 from the expected function type at each use."
    :type-checks? true :diverges? false :fuel 50}

   {:name "check-test L136"
    :expr '(ann (app (fn [x] [1 2]) 1) (Seq ?))
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type (Seq ?). Note in
                 the test: ?, {} |-w app => (All [a b] [[a :-> b] a :-> b]) ?, {} |-w
                 (fn [x] [1 2]) => (Closure {} (fn [x] [1 2])) ?, {} |-w 1 => Int {}
                 |-{a,b} (Closure {} (fn [x] [1 2])) <: [a :-> b] => {} |-{a,b} Int <:
                 a => {Int <: a <: Any} {} |-{a,b} b <: Any => {Nothing <: b <: Any}
                 ------------------------------------- ?, {} |-w (app (fn [x] [1 2]) 1)
                 => ?"
    :type-checks? true :diverges? false :fuel 50}

   {:name "id-cast-test L255"
    :expr '(ann (fn [x] x) (All [a] [a :-> a]))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type (All [a] [a :-> a])."
    :type-checks? true :diverges? false :fuel 10}

   {:name "id-cast-test L282"
    :expr '(ann id (All [a b] [(I a b) :-> a]))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type (All [a b] [(I a b) :-> a]). Note in the test: eg.
                 [(I Int Bool) :-> Bool] eg. [(I Int Bool) :-> Int]"
    :type-checks? true :diverges? false :fuel 20}

   {:name "id-cast-test L288"
    :expr '(ann id (All [a b] [a :-> (I a b)]))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type (All [a b] [a :-> (I a b)]). Note in the test: eg.
                 [Int :-> (I Bool Int)] eg. [Bool :-> (I Bool Int)]"
    :type-checks? false :diverges? false :fuel 10}

   {:name "check-test L162"
    :expr '(ann (app0 (fn [x] x)) [Int :-> Int])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [Int :-> Int]."
    :type-checks? true :diverges? false :fuel 50}

   {:name "check-test L165"
    :expr '(ann (app0 (fn [x] x)) [Num :-> Num])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [Num :-> Num]."
    :type-checks? true :diverges? false :fuel 50}

   {:name "kami89-3.1 L1157"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] P)
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L115"
    :expr '(ann (fn [x] [1 2]) [? :-> (Seq Int)])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [? :-> (Seq Int)].
                 Note in the test: again: sort of weird but I don't think this is
                 unsound, because you need to provide an [Int -> Nothing] function to
                 invoke it"
    :type-checks? true :diverges? false :fuel 20}

   {:name "reduce-test L997"
    :expr '(ann appid [[Int :-> Int] Int :-> Int])
    :explanation "Higher-order polymorphic functions (reduce, appid) applied to other
                 functions. These are checked with no expected type, so the checker
                 infers the result. The test expects the type [[Int :-> Int] Int :->
                 Int]."
    :type-checks? true :diverges? false :fuel 20}

   {:name "polymorphic-upcast L1768"
    :expr '(ann app (All [a] [[a :-> a] a :-> a]))
    :explanation "Polymorphic upcasts: app and id annotated with (All ...) types. A
                 sound upcast checks; an unsound one (tc-err) is rejected. The test
                 expects the type (All [a] [[a :-> a] a :-> a])."
    :type-checks? true :diverges? false :fuel 20}

   {:name "reduce-test L1023"
    :expr '(reduce (fn [x y] (ann x Num)) 0 [1 2 3])
    :explanation "Higher-order polymorphic functions (reduce, appid) applied to other
                 functions. These are checked with no expected type, so the checker
                 infers the result."
    :type-checks? true :diverges? false :fuel 50}

   {:name "reduce-test L1028"
    :expr '(reduce (fn [x y] (ann x Int)) 0 [1 2 3])
    :explanation "Higher-order polymorphic functions (reduce, appid) applied to other
                 functions. These are checked with no expected type, so the checker
                 infers the result."
    :type-checks? true :diverges? false :fuel 50}

   {:name "kami89-3.1 L1163"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (P 1))
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 20}

   {:name "polymorphic-upcast L1765"
    :expr '(ann app (All [b a] [[a :-> b] a :-> b]))
    :explanation "Polymorphic upcasts: app and id annotated with (All ...) types. A
                 sound upcast checks; an unsound one (tc-err) is rejected. The test
                 expects the type (All [b a] [[a :-> b] a :-> b])."
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L109"
    :expr '(ann (fn [f] (f 1)) [[Int :-> ?] :-> Int])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [[Int :-> ?] :->
                 Int]. Note in the test: again: sort of weird but I don't think this is
                 unsound, because you need to provide an [Int -> Nothing] function to
                 invoke it"
    :type-checks? true :diverges? false :fuel 20}

   {:name "check-test L195"
    :expr '(ann ((comp (fn [x] x) (fn [x] x)) 1) Int)
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type Int."
    :type-checks? true :diverges? false :fuel 50}

   {:name "check-test L224"
    :expr '(ann (fn [a b c] c) [Int :-> Int :-> Int])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [Int :-> Int :->
                 Int]. Note in the test: Transducers"
    :type-checks? false :diverges? false :fuel 1}

   {:name "id-cast-test L272"
    :expr '(ann id (All [a b] [(U a b) :-> (U a b)]))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type (All [a b] [(U a b) :-> (U a b)])."
    :type-checks? true :diverges? false :fuel 20}

   {:name "id-cast-test L274"
    :expr '(ann id (All [a b] [(I a b) :-> (I a b)]))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type (All [a b] [(I a b) :-> (I a b)])."
    :type-checks? true :diverges? false :fuel 20}

   {:name "id-cast-test L276"
    :expr '(ann id (All [a b] [(I a b) :-> (I b a)]))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type (All [a b] [(I a b) :-> (I b a)])."
    :type-checks? true :diverges? false :fuel 20}

   {:name "polymorphic-upcast L1775"
    :expr '(ann app (All [b] [[Int :-> b] Int :-> b]))
    :explanation "Polymorphic upcasts: app and id annotated with (All ...) types. A
                 sound upcast checks; an unsound one (tc-err) is rejected. The test
                 expects the type (All [b] [[Int :-> b] Int :-> b])."
    :type-checks? true :diverges? false :fuel 20}

   {:name "polymorphic-upcast L1778"
    :expr '(ann app (All [a] [[a :-> Int] a :-> Int]))
    :explanation "Polymorphic upcasts: app and id annotated with (All ...) types. A
                 sound upcast checks; an unsound one (tc-err) is rejected. The test
                 expects the type (All [a] [[a :-> Int] a :-> Int])."
    :type-checks? true :diverges? false :fuel 20}

   {:name "polymorphic-upcast L1782"
    :expr '(ann app (All [a b] [[a :-> Int] a :-> b]))
    :explanation "Polymorphic upcasts: app and id annotated with (All ...) types. A
                 sound upcast checks; an unsound one (tc-err) is rejected. The test
                 expects the type (All [a b] [[a :-> Int] a :-> b])."
    :type-checks? false :diverges? false :fuel 10}

   {:name "id-cast-test L290"
    :expr '(ann id (All [a b c] [(I a c) :-> (I a b)]))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type (All [a b c] [(I a c) :-> (I a b)]). Note in the
                 test: eg. [Int :-> (I Bool Int)] eg. [Bool :-> (I Bool Int)]"
    :type-checks? false :diverges? false :fuel 20}

   {:name "id-cast-test L296"
    :expr '(ann id (All [a b c] [(U a b) :-> (U a c)]))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type (All [a b c] [(U a b) :-> (U a c)]). Note in the
                 test: eg. [Int :-> (I Bool Int)] eg. [Bool :-> (I Bool Int)]"
    :type-checks? false :diverges? false :fuel 20}

   {:name "id-cast-test L298"
    :expr '(let [f (ann id (All [a] [a :-> a]))] (f 1))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. Note in the
                 test: eg. [Int :-> (I Bool Int)] eg. [Bool :-> (I Bool Int)]"
    :type-checks? true :diverges? false :fuel 50}

   {:name "id-cast-test L447"
    :expr '(ann (let [id (fn [a] a)] id) [Int :-> Int])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [Int :-> Int]. Note in the test: return id"
    :type-checks? true :diverges? false :fuel 20}

   {:name "id-cast-test L468"
    :expr '(ann (fn [f] (f 1)) [[Int :-> Any] :-> Any])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [[Int :-> Any] :-> Any]. Note in the test: invoke f1"
    :type-checks? true :diverges? false :fuel 20}

   {:name "kami89-3.1 L1169"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (P (P 1)))
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 50}

   {:name "polymorphic-upcast L1780"
    :expr '(ann app (All [a] [[a :-> Int] Int :-> Int]))
    :explanation "Polymorphic upcasts: app and id annotated with (All ...) types. A
                 sound upcast checks; an unsound one (tc-err) is rejected. The test
                 expects the type (All [a] [[a :-> Int] Int :-> Int])."
    :type-checks? false :diverges? false :fuel 10}

   {:name "check-test L206"
    :expr '(ann (comp (fn [x] x) (fn [x] x)) [? :-> Any])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [? :-> Any]. Note
                 in the test: [Int :-> Int] FIXME"
    :type-checks? true :diverges? false :fuel 50}

   {:name "check-test L211"
    :expr '(ann (comp (fn [x] x) (fn [x] x)) [? :-> Int])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [? :-> Int]. Note
                 in the test: FIXME"
    :type-checks? true :diverges? false :fuel 50}

   {:name "eval-test L247"
    :expr '((let [a 1] (ann (fn [x] a) [Any :-> Any])) 2)
    :explanation "Evaluation of checked forms: the value the form computes. These agree
                 with the types the checker gives the same forms. Note in the test:
                 closures"
    :type-checks? true :diverges? false :fuel 50}

   {:name "id-cast-test L284"
    :expr '(ann id (All [a b c] [(I a b c) :-> (I a c)]))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type (All [a b c] [(I a b c) :-> (I a c)]). Note in the
                 test: eg. [(I Int Bool) :-> Bool] eg. [(I Int Bool) :-> Int]"
    :type-checks? true :diverges? false :fuel 50}

   {:name "id-cast-test L896"
    :expr '(let [f (ann id (All [a b] [a :-> b]))] (f 1))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. Note in the
                 test: f1 + f2"
    :type-checks? false :diverges? false :fuel 10}

   {:name "reduce-test L1037"
    :expr '(ann (reduce (fn [x y] x) 0 [1 2 3]) (Seq Int))
    :explanation "Higher-order polymorphic functions (reduce, appid) applied to other
                 functions. These are checked with no expected type, so the checker
                 infers the result. The test expects the type (Seq Int)."
    :type-checks? false :diverges? false :fuel 20}

   {:name "polymorphic-upcast L1770"
    :expr '(ann app (All [a1 b1] [[a1 :-> b1] b1 :-> a1]))
    :explanation "Polymorphic upcasts: app and id annotated with (All ...) types. A
                 sound upcast checks; an unsound one (tc-err) is rejected. The test
                 expects the type (All [a1 b1] [[a1 :-> b1] b1 :-> a1])."
    :type-checks? false :diverges? false :fuel 10}

   {:name "polymorphic-upcast L1772"
    :expr '(ann app (All [a1 b1] [[b1 :-> a1] b1 :-> b1]))
    :explanation "Polymorphic upcasts: app and id annotated with (All ...) types. A
                 sound upcast checks; an unsound one (tc-err) is rejected. The test
                 expects the type (All [a1 b1] [[b1 :-> a1] b1 :-> b1])."
    :type-checks? false :diverges? false :fuel 10}

   {:name "check-test L177"
    :expr '(ann (comp (fn [x] x) (fn [x] x)) [Int :-> Int])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [Int :-> Int]."
    :type-checks? true :diverges? false :fuel 50}

   {:name "check-test L199"
    :expr '(ann ((comp (fn [x] x) (fn [x] x)) 1) (Seq Int))
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type (Seq Int)."
    :type-checks? false :diverges? false :fuel 50}

   {:name "kami89-3.1 L1175"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (P (P (P 1))))
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 50}

   {:name "kami89-3.5 L1438"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (P (fn [y] y)))
    :explanation "Kanellakis & Mitchell, Example 3.5: pairs composed with let. This is
                 where ML's printed types grow doubly exponentially. Symbolic closure
                 environments share structure (a DAG), so the printed type grows
                 exponentially with one level, while the closure expression stays
                 constant. Note in the test: some tests for the above notes"
    :type-checks? true :diverges? false :fuel 20}

   {:name "kami89-3.1 L1181"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (P (P (P (P 1)))))
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 50}

   {:name "banerjee-test L2063"
    :expr '((fn [f] ((fn [x] (f (fn [u] u))) (f 0))) (fn [v] v))
    :explanation "Banerjee's modular, polyvariant closure analysis: a function f is used
                 at two instantiations, so its symbolic closure is applied at each
                 invocation site, and the result is a closure over the unannotated
                 argument."
    :type-checks? true :diverges? false :fuel 50}

   {:name "check-test L186"
    :expr '(ann (comp (fn [x] x) (fn [x] x)) [Int :-> (Seq Int)])
    :explanation "Checking with no expected type: the test passes ? where an expected
                 type would go, which means there is none, so the checker infers the
                 type of the expression. The other examples here have an explicit
                 expected type, which the checker can reject. Inside a type, ? is a
                 hole the checker fills in: (ann e [? :-> Int]) asks it to infer the
                 missing part. This test covers application, composition, and unused
                 arguments; [Nothing :-> ...] is a function that accepts any argument
                 because it never uses it. The test expects the type [Int :-> (Seq
                 Int)]."
    :type-checks? false :diverges? false :fuel 50}

   {:name "id-cast-test L278"
    :expr '(ann id (All [a b] [(Seq (I a b)) :-> (Seq (I b a))]))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type (All [a b] [(Seq (I a b)) :-> (Seq (I b a))])."
    :type-checks? true :diverges? false :fuel 20}

   {:name "kami89-3.5 L1444"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (P (P (fn [y] y))))
    :explanation "Kanellakis & Mitchell, Example 3.5: pairs composed with let. This is
                 where ML's printed types grow doubly exponentially. Symbolic closure
                 environments share structure (a DAG), so the printed type grows
                 exponentially with one level, while the closure expression stays
                 constant. Note in the test: some tests for the above notes"
    :type-checks? true :diverges? false :fuel 50}

   {:name "reduce-test L1003"
    :expr '(reduce (ann (fn [x y] x) [Int Int :-> Int]) 0 [1 2 3])
    :explanation "Higher-order polymorphic functions (reduce, appid) applied to other
                 functions. These are checked with no expected type, so the checker
                 infers the result."
    :type-checks? true :diverges? false :fuel 50}

   {:name "id-cast-test L292"
    :expr '(ann id (All [a b c] [(Seq (I a c)) :-> (Seq (I a b))]))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type (All [a b c] [(Seq (I a c)) :-> (Seq (I a b))]). Note
                 in the test: eg. [Int :-> (I Bool Int)] eg. [Bool :-> (I Bool Int)]"
    :type-checks? false :diverges? false :fuel 20}

   {:name "fancy-polymorphic-upcast L915"
    :expr '(ann comp (All [a] [[a :-> a] [a :-> a] :-> [a :-> a]]))
    :explanation "Polymorphic functions annotated with more general types: an upcast
                 (All ...) must still be a valid instantiation of the function's
                 inferred type. Sound upcasts check, unsound ones are rejected. The
                 test expects the type (All [a] [[a :-> a] [a :-> a] :-> [a :-> a]])."
    :type-checks? true :diverges? false :fuel 50}

   {:name "polymorphic-upcast L1786"
    :expr '(ann (comp (fn [x] x) (fn [x] x)) (All [a b] [a :-> b]))
    :explanation "Polymorphic upcasts: app and id annotated with (All ...) types. A
                 sound upcast checks; an unsound one (tc-err) is rejected. The test
                 expects the type (All [a b] [a :-> b])."
    :type-checks? false :diverges? false :fuel 50}

   {:name "fancy-polymorphic-upcast L924"
    :expr '(ann (comp (fn [x] x) (fn [x] x)) (All [a1] [a1 :-> a1]))
    :explanation "Polymorphic functions annotated with more general types: an upcast
                 (All ...) must still be a valid instantiation of the function's
                 inferred type. Sound upcasts check, unsound ones are rejected. The
                 test expects the type (All [a1] [a1 :-> a1])."
    :type-checks? true :diverges? false :fuel 100}

   {:name "kami89-3.1 L1192"
    :expr '((fn [x] (fn [z] (z x x))) ((fn [x] (fn [z] (z x x))) 1))
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 20}

   {:name "kami89-3.4 L1335"
    :expr '(let [x0 1] (let [x1 ((fn [x] (fn [z] (z x x))) x0)] x1))
    :explanation "Kanellakis & Mitchell, Example 3.4: the same pairs composed with let.
                 The printed type grows linearly with the nested symbolic closure
                 environments, while the closure's expression stays the constant (fn
                 [z] (z x x)). Note in the test: inline P"
    :type-checks? true :diverges? false :fuel 50}

   {:name "fancy-polymorphic-upcast L920"
    :expr '(ann comp (All [a b] [[b :-> a] [a :-> b] :-> [a :-> a]]))
    :explanation "Polymorphic functions annotated with more general types: an upcast
                 (All ...) must still be a valid instantiation of the function's
                 inferred type. Sound upcasts check, unsound ones are rejected. The
                 test expects the type (All [a b] [[b :-> a] [a :-> b] :-> [a :-> a]])."
    :type-checks? true :diverges? false :fuel 50}

   {:name "kami89-3.5 L1450"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (P (P (P (fn [y] y)))))
    :explanation "Kanellakis & Mitchell, Example 3.5: pairs composed with let. This is
                 where ML's printed types grow doubly exponentially. Symbolic closure
                 environments share structure (a DAG), so the printed type grows
                 exponentially with one level, while the closure expression stays
                 constant. Note in the test: some tests for the above notes"
    :type-checks? true :diverges? false :fuel 50}

   {:name "fancy-polymorphic-upcast L910"
    :expr '(ann comp (All [c a b] [[b :-> c] [a :-> b] :-> [a :-> c]]))
    :explanation "Polymorphic functions annotated with more general types: an upcast
                 (All ...) must still be a valid instantiation of the function's
                 inferred type. Sound upcasts check, unsound ones are rejected. The
                 test expects the type (All [c a b] [[b :-> c] [a :-> b] :-> [a :->
                 c]])."
    :type-checks? true :diverges? false :fuel 50}

   {:name "kami89-3.4 L1286"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (let [x0 (fn [x] x)] x0))
    :explanation "Kanellakis & Mitchell, Example 3.4: the same pairs composed with let.
                 The printed type grows linearly with the nested symbolic closure
                 environments, while the closure's expression stays the constant (fn
                 [z] (z x x))."
    :type-checks? true :diverges? false :fuel 20}

   {:name "id-cast-test L451"
    :expr '(ann (let [id (fn [a] (fn [b] b))] id) [Int :-> [Int :-> Int]])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [Int :-> [Int :-> Int]]. Note in the test: return id"
    :type-checks? true :diverges? false :fuel 50}

   {:name "id-cast-test L473"
    :expr '(ann (fn [f] (f (fn [a] a))) [[[Int :-> Int] :-> Any] :-> Any])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [[[Int :-> Int] :-> Any] :-> Any]."
    :type-checks? true :diverges? false :fuel 20}

   {:name "fancy-polymorphic-upcast L928"
    :expr '(ann (mapT inc) (All [r1] [[r1 Int :-> r1] :-> [r1 Int :-> r1]]))
    :explanation "Polymorphic functions annotated with more general types: an upcast
                 (All ...) must still be a valid instantiation of the function's
                 inferred type. Sound upcasts check, unsound ones are rejected. The
                 test expects the type (All [r1] [[r1 Int :-> r1] :-> [r1 Int :->
                 r1]]). Note in the test: like annotating (Transducer Int Int)"
    :type-checks? true :diverges? false :fuel 50}

   {:name "fancy-polymorphic-upcast L965"
    :expr '(ann (mapT inc) (All [r1] [[r1 Num :-> r1] :-> [r1 Int :-> r1]]))
    :explanation "Polymorphic functions annotated with more general types: an upcast
                 (All ...) must still be a valid instantiation of the function's
                 inferred type. Sound upcasts check, unsound ones are rejected. The
                 test expects the type (All [r1] [[r1 Num :-> r1] :-> [r1 Int :->
                 r1]]). Note in the test: TODO"
    :type-checks? true :diverges? false :fuel 50}

   {:name "fancy-polymorphic-upcast L930"
    :expr '(ann (mapT inc) (All [r1 r2] [[r1 Int :-> r1] :-> [r2 Int :-> r2]]))
    :explanation "Polymorphic functions annotated with more general types: an upcast
                 (All ...) must still be a valid instantiation of the function's
                 inferred type. Sound upcasts check, unsound ones are rejected. The
                 test expects the type (All [r1 r2] [[r1 Int :-> r1] :-> [r2 Int :->
                 r2]]). Note in the test: like annotating (Transducer Int Int)"
    :type-checks? false :diverges? false :fuel 50}

   {:name "fancy-polymorphic-upcast L933"
    :expr '(ann (mapT inc) (All [r1 r2] [[r1 Int :-> r1] :-> [r1 Int :-> r1]]))
    :explanation "Polymorphic functions annotated with more general types: an upcast
                 (All ...) must still be a valid instantiation of the function's
                 inferred type. Sound upcasts check, unsound ones are rejected. The
                 test expects the type (All [r1 r2] [[r1 Int :-> r1] :-> [r1 Int :->
                 r1]]). Note in the test: like annotating (Transducer Int Int)"
    :type-checks? true :diverges? false :fuel 50}

   {:name "kami89-3.5 L1461"
    :expr '(let [P (fn [x] (fn [z] (z x x)))] (let [x1 (fn [x] (P x))] (x1 1)))
    :explanation "Kanellakis & Mitchell, Example 3.5: pairs composed with let. This is
                 where ML's printed types grow doubly exponentially. Symbolic closure
                 environments share structure (a DAG), so the printed type grows
                 exponentially with one level, while the closure expression stays
                 constant. Note in the test: example 3.5 starts here"
    :type-checks? true :diverges? false :fuel 50}

   {:name "fancy-polymorphic-upcast L977"
    :expr '(ann (mapT (fn [x] x)) (All [r1] [[r1 ? :-> r1] :-> [r1 Int :-> r1]]))
    :explanation "Polymorphic functions annotated with more general types: an upcast
                 (All ...) must still be a valid instantiation of the function's
                 inferred type. Sound upcasts check, unsound ones are rejected. The
                 test expects the type (All [r1] [[r1 ? :-> r1] :-> [r1 Int :-> r1]]).
                 Note in the test: FIXME"
    :type-checks? true :diverges? false :fuel 100}

   {:name "fancy-polymorphic-upcast L963"
    :expr '(ann (mapT (fn [x] x)) (All [r1] [[r1 Int :-> r1] :-> [r1 Int :-> r1]]))
    :explanation "Polymorphic functions annotated with more general types: an upcast
                 (All ...) must still be a valid instantiation of the function's
                 inferred type. Sound upcasts check, unsound ones are rejected. The
                 test expects the type (All [r1] [[r1 Int :-> r1] :-> [r1 Int :->
                 r1]]). Note in the test: TODO"
    :type-checks? true :diverges? false :fuel 100}

   {:name "id-cast-test L804"
    :expr '(ann
             (fn [x y] (fn [z] (z x y)))
             (All [a b c] [a b :-> [[a b :-> c] :-> c]]))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type (All [a b c] [a b :-> [[a b :-> c] :-> c]]). Note in
                 the test: pair"
    :type-checks? true :diverges? false :fuel 20}

   {:name "kami89-3.4 L1293"
    :expr '(let [P (fn [x] (fn [z] (z x x)))]
             (let [x0 (fn [x] x)] (let [x1 (P x0)] x1)))
    :explanation "Kanellakis & Mitchell, Example 3.4: the same pairs composed with let.
                 The printed type grows linearly with the nested symbolic closure
                 environments, while the closure's expression stays the constant (fn
                 [z] (z x x))."
    :type-checks? true :diverges? false :fuel 50}

   {:name "reduce-test L1009"
    :expr '(reduce
             (ann (fn [x y] x) (IFn [Int Int :-> Int] [Num Num :-> Num]))
             0
             [1 2 3])
    :explanation "Higher-order polymorphic functions (reduce, appid) applied to other
                 functions. These are checked with no expected type, so the checker
                 infers the result."
    :type-checks? true :diverges? false :fuel 50}

   {:name "kami89-3.1 L1200"
    :expr '((fn [x] (fn [z] (z x x)))
             ((fn [x] (fn [z] (z x x))) ((fn [x] (fn [z] (z x x))) 1)))
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 50}

   {:name "reduce-test L1016"
    :expr '(reduce
             (ann (fn [x y] x) (IFn [Int Int :-> Int] [Num Num :-> Num]))
             0
             [(ann 1 Num) 2 3])
    :explanation "Higher-order polymorphic functions (reduce, appid) applied to other
                 functions. These are checked with no expected type, so the checker
                 infers the result."
    :type-checks? true :diverges? false :fuel 50}

   {:name "kami89-3.1 L1242"
    :expr '(let [comp (fn [f g] (fn [x] (f (g x))))]
             (let [P (fn [x] (fn [z] (z x x)))] (comp P P)))
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 50}

   {:name "kami89-3.4 L1347"
    :expr '(let [x0 1]
             (let [x1 ((fn [x] (fn [z] (z x x))) x0)
                   x2 ((fn [x] (fn [z] (z x x))) x1)]
               x2))
    :explanation "Kanellakis & Mitchell, Example 3.4: the same pairs composed with let.
                 The printed type grows linearly with the nested symbolic closure
                 environments, while the closure's expression stays the constant (fn
                 [z] (z x x))."
    :type-checks? true :diverges? false :fuel 50}

   {:name "id-cast-test L811"
    :expr '(let [pair (ann
                        (fn [x y] (fn [z] (z x y)))
                        (All [a b c] [a b :-> [[a b :-> c] :-> c]]))]
             pair)
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. Note in the
                 test: pair"
    :type-checks? true :diverges? false :fuel 50}

   {:name "kami89-3.4 L1301"
    :expr '(let [P (fn [x] (fn [z] (z x x)))]
             (let [x0 (fn [x] x)] (let [x1 (P x0)] (let [x2 (P x1)] x2))))
    :explanation "Kanellakis & Mitchell, Example 3.4: the same pairs composed with let.
                 The printed type grows linearly with the nested symbolic closure
                 environments, while the closure's expression stays the constant (fn
                 [z] (z x x))."
    :type-checks? true :diverges? false :fuel 100}

   {:name "kami89-3.1 L1251"
    :expr '(let [comp (fn [f g] (fn [x] (f (g x))))]
             (let [P (fn [x] (fn [z] (z x x)))] (comp (comp P P) P)))
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 50}

   {:name "giannini-rocca-term L1560"
    :expr '(let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))]
             ((fn [x] (fn [y] ((y (x I)) (x K)))) D))
    :explanation "A term from Giannini and Rocca, 'Characterization of typings in
                 polymorphic type discipline', with no higher-order polymorphic type.
                 The checker either finds its type or hits its limit."
    :type-checks? true :diverges? false :fuel 50}

   {:name "kami89-3.5 L1474"
    :expr '(let [P (fn [x] (fn [z] (z x x)))]
             (let [x1 (fn [x] (P x))] (let [x2 (fn [y] (x1 (x1 y)))] (x2 1))))
    :explanation "Kanellakis & Mitchell, Example 3.5: pairs composed with let. This is
                 where ML's printed types grow doubly exponentially. Symbolic closure
                 environments share structure (a DAG), so the printed type grows
                 exponentially with one level, while the closure expression stays
                 constant."
    :type-checks? true :diverges? false :fuel 100}

   {:name "kami89-3.1 L1260"
    :expr '(let [comp (fn [f g] (fn [x] (f (g x))))]
             (let [P (fn [x] (fn [z] (z x x)))] (comp (comp (comp P P) P) P)))
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 50}

   {:name "kami89-3.1 L1211"
    :expr '((fn [x] (fn [z] (z x x)))
             ((fn [x] (fn [z] (z x x)))
               ((fn [x] (fn [z] (z x x))) ((fn [x] (fn [z] (z x x))) 1))))
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 50}

   {:name "kami89-3.4 L1310"
    :expr '(let [P (fn [x] (fn [z] (z x x)))]
             (let [x0 (fn [x] x)]
               (let [x1 (P x0)] (let [x2 (P x1)] (let [x3 (P x2)] x3)))))
    :explanation "Kanellakis & Mitchell, Example 3.4: the same pairs composed with let.
                 The printed type grows linearly with the nested symbolic closure
                 environments, while the closure's expression stays the constant (fn
                 [z] (z x x))."
    :type-checks? true :diverges? false :fuel 100}

   {:name "kami89-3.1 L1269"
    :expr '(let [comp (fn [f g] (fn [x] (f (g x))))]
             (let [P (fn [x] (fn [z] (z x x)))]
               (comp (comp (comp (comp P P) P) P) P)))
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 100}

   {:name "giannini-rocca-term L1585"
    :expr '(ann
             (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))]
               ((fn [x] (fn [y] ((y (x I)) (x K)))) D))
             [Any :-> ?])
    :explanation "A term from Giannini and Rocca, 'Characterization of typings in
                 polymorphic type discipline', with no higher-order polymorphic type.
                 The checker either finds its type or hits its limit. The test expects
                 the type [Any :-> ?]."
    :type-checks? false :diverges? false :fuel 100}

   {:name "kami89-3.4 L1368"
    :expr '(let [x0 1]
             (let [x1 ((fn [x] (fn [z] (z x x))) x0)
                   x2 ((fn [x] (fn [z] (z x x))) x1)
                   x3 ((fn [x] (fn [z] (z x x))) x2)]
               x3))
    :explanation "Kanellakis & Mitchell, Example 3.4: the same pairs composed with let.
                 The printed type grows linearly with the nested symbolic closure
                 environments, while the closure's expression stays the constant (fn
                 [z] (z x x))."
    :type-checks? true :diverges? false :fuel 100}

   {:name "giannini-rocca-term L1597"
    :expr '(ann
             (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))]
               ((fn [x] (fn [y] ((y (x I)) (x K)))) D))
             [[Any :-> Any] :-> ?])
    :explanation "A term from Giannini and Rocca, 'Characterization of typings in
                 polymorphic type discipline', with no higher-order polymorphic type.
                 The checker either finds its type or hits its limit. The test expects
                 the type [[Any :-> Any] :-> ?]."
    :type-checks? false :diverges? false :fuel 100}

   {:name "giannini-rocca-term L1610"
    :expr '(ann
             (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))]
               ((fn [x] (fn [y] ((y (x I)) (x K)))) D))
             [[? :-> [? :-> ?]] :-> ?])
    :explanation "A term from Giannini and Rocca, 'Characterization of typings in
                 polymorphic type discipline', with no higher-order polymorphic type.
                 The checker either finds its type or hits its limit. The test expects
                 the type [[? :-> [? :-> ?]] :-> ?]."
    :type-checks? true :diverges? false :fuel 100}

   {:name "kami89-3.4 L1320"
    :expr '(let [P (fn [x] (fn [z] (z x x)))]
             (let [x0 (fn [x] x)]
               (let [x1 (P x0)]
                 (let [x2 (P x1)] (let [x3 (P x2)] (let [x4 (P x3)] x4))))))
    :explanation "Kanellakis & Mitchell, Example 3.4: the same pairs composed with let.
                 The printed type grows linearly with the nested symbolic closure
                 environments, while the closure's expression stays the constant (fn
                 [z] (z x x))."
    :type-checks? true :diverges? false :fuel 100}

   {:name "kami89-3.5 L1489"
    :expr '(let [P (fn [x] (fn [z] (z x x)))]
             (let [x1 (fn [x] (P x))]
               (let [x2 (fn [y] (x1 (x1 y)))]
                 (let [x3 (fn [y] (x2 (x2 y)))] (x3 1)))))
    :explanation "Kanellakis & Mitchell, Example 3.5: pairs composed with let. This is
                 where ML's printed types grow doubly exponentially. Symbolic closure
                 environments share structure (a DAG), so the printed type grows
                 exponentially with one level, while the closure expression stays
                 constant."
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "giannini-rocca-term L1623"
    :expr '(ann
             (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))]
               ((fn [x] (fn [y] ((y (x I)) (x K)))) D))
             [[? :-> [? :-> Int]] :-> ?])
    :explanation "A term from Giannini and Rocca, 'Characterization of typings in
                 polymorphic type discipline', with no higher-order polymorphic type.
                 The checker either finds its type or hits its limit. The test expects
                 the type [[? :-> [? :-> Int]] :-> ?]."
    :type-checks? true :diverges? false :fuel 100}

   {:name "ycomb L1048"
    :expr '(let [Y (fn [f]
                     ((fn [g] (fn [x] (f (g g) x)))
                       (fn [g] (fn [x] (f (g g) x)))))]
             (let [compute (Y (fn [f x] (+ 1 (f x))))] (compute 1)))
    :explanation "The Y combinator recurses through self-application. Without
                 annotations the checker cannot finish, so it hits its checking limit:
                 it gives up instead of looping. Note in the test: hits checking limit"
    :type-checks? false :diverges? false :fuel "100+"}

   {:name "giannini-rocca-term L1746"
    :expr '(let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))]
             (let [GR ((fn [x] (fn [y] ((y (x I)) (x K)))) D)]
               (GR (fn [_] (fn [_] 42)))))
    :explanation "A term from Giannini and Rocca, 'Characterization of typings in
                 polymorphic type discipline', with no higher-order polymorphic type.
                 The checker either finds its type or hits its limit."
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "id-cast-test L616"
    :expr '(let [pair (ann
                        (fn [x y] (fn [z] (z x y)))
                        (All [a b c] [a b :-> [[a b :-> c] :-> c]]))
                 fst (fn [p] (p (fn [x y] x)))]
             (fst (pair 1 2)))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. Note in the
                 test: regression test for missing constraints for variable upper/lower
                 bounds"
    :type-checks? true :diverges? false :fuel 100}

   {:name "id-cast-test L847"
    :expr '(let [pair (ann
                        (fn [x y] (fn [z] (z x y)))
                        (All [a b c] [a b :-> [[a b :-> c] :-> c]]))]
             (let [x1 (fn [y] (pair y y))] (x1 (fn [x] x))))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. Note in the
                 test: inferring pair+f1"
    :type-checks? true :diverges? false :fuel 100}

   {:name "giannini-rocca-term L1666"
    :expr '(ann
             (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))]
               ((fn [x] (fn [y] ((y (x I)) (x K)))) D))
             [[Any :-> [Any :-> Any]] :-> ?])
    :explanation "A term from Giannini and Rocca, 'Characterization of typings in
                 polymorphic type discipline', with no higher-order polymorphic type.
                 The checker either finds its type or hits its limit. The test expects
                 the type [[Any :-> [Any :-> Any]] :-> ?]."
    :type-checks? true :diverges? false :fuel 100}

   {:name "giannini-rocca-term L1679"
    :expr '(ann
             (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))]
               ((fn [x] (fn [y] ((y (x I)) (x K)))) D))
             [[Any :-> [Any :-> Int]] :-> ?])
    :explanation "A term from Giannini and Rocca, 'Characterization of typings in
                 polymorphic type discipline', with no higher-order polymorphic type.
                 The checker either finds its type or hits its limit. The test expects
                 the type [[Any :-> [Any :-> Int]] :-> ?]."
    :type-checks? true :diverges? false :fuel 100}

   {:name "giannini-rocca-term L1691"
    :expr '(ann
             (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))]
               ((fn [x] (fn [y] ((y (x I)) (x K)))) D))
             [[Any :-> [Any :-> Int]] :-> Int])
    :explanation "A term from Giannini and Rocca, 'Characterization of typings in
                 polymorphic type discipline', with no higher-order polymorphic type.
                 The checker either finds its type or hits its limit. The test expects
                 the type [[Any :-> [Any :-> Int]] :-> Int]."
    :type-checks? true :diverges? false :fuel 100}

   {:name "kami89-3.1 L1225"
    :expr '((fn [x] (fn [z] (z x x)))
             ((fn [x] (fn [z] (z x x)))
               ((fn [x] (fn [z] (z x x)))
                 ((fn [x] (fn [z] (z x x))) ((fn [x] (fn [z] (z x x))) 1)))))
    :explanation "Kanellakis & Mitchell (POPL 1989), Example 3.1: composing
                 lambda-encoded pairs without let. The symbolic closure types grow
                 linearly, because their environments grow linearly."
    :type-checks? true :diverges? false :fuel 50}

   {:name "giannini-rocca-term L1636"
    :expr '(ann
             (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))]
               ((fn [x] (fn [y] ((y (x I)) (x K)))) D))
             (All [a] [[? :-> [? :-> a]] :-> ?]))
    :explanation "A term from Giannini and Rocca, 'Characterization of typings in
                 polymorphic type discipline', with no higher-order polymorphic type.
                 The checker either finds its type or hits its limit. The test expects
                 the type (All [a] [[? :-> [? :-> a]] :-> ?])."
    :type-checks? true :diverges? false :fuel 100}

   {:name "giannini-rocca-term L1703"
    :expr '(ann
             (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))]
               ((fn [x] (fn [y] ((y (x I)) (x K)))) D))
             [[[Int :-> Int] :-> [Any :-> Int]] :-> Int])
    :explanation "A term from Giannini and Rocca, 'Characterization of typings in
                 polymorphic type discipline', with no higher-order polymorphic type.
                 The checker either finds its type or hits its limit. The test expects
                 the type [[[Int :-> Int] :-> [Any :-> Int]] :-> Int]."
    :type-checks? true :diverges? false :fuel 100}

   {:name "giannini-rocca-term L1649"
    :expr '(ann
             (fn [i]
               ((let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))]
                  ((fn [x] (fn [y] ((y (x I)) (x K)))) D))
                 (fn [_] (fn [_] i))))
             (All [a] [a :-> a]))
    :explanation "A term from Giannini and Rocca, 'Characterization of typings in
                 polymorphic type discipline', with no higher-order polymorphic type.
                 The checker either finds its type or hits its limit. The test expects
                 the type (All [a] [a :-> a])."
    :type-checks? true :diverges? false :fuel 100}

   {:name "kami89-3.4 L1393"
    :expr '(let [x0 1]
             (let [x1 ((fn [x] (fn [z] (z x x))) x0)
                   x2 ((fn [x] (fn [z] (z x x))) x1)
                   x3 ((fn [x] (fn [z] (z x x))) x2)
                   x4 ((fn [x] (fn [z] (z x x))) x3)]
               x4))
    :explanation "Kanellakis & Mitchell, Example 3.4: the same pairs composed with let.
                 The printed type grows linearly with the nested symbolic closure
                 environments, while the closure's expression stays the constant (fn
                 [z] (z x x))."
    :type-checks? true :diverges? false :fuel 100}

   {:name "id-cast-test L457"
    :expr '(ann
             ((let [pair (fn [x] (fn [sel] ((sel x) x)))]
                (let [p1 (fn [x] (pair x)) zero (fn [x] x)]
                  (fn [sel] ((p1 zero) sel))))
               (fn [fst] (fn [snd] fst)))
             [Int :-> Int])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [Int :-> Int]. Note in the test: invoke f1"
    :type-checks? true :diverges? false :fuel 100}

   {:name "kami89-3.5 L1506"
    :expr '(let [P (fn [x] (fn [z] (z x x)))]
             (let [x1 (fn [x] (P x))]
               (let [x2 (fn [y] (x1 (x1 y)))]
                 (let [x3 (fn [y] (x2 (x2 y)))]
                   (let [x4 (fn [y] (x3 (x3 y)))] (x4 1))))))
    :explanation "Kanellakis & Mitchell, Example 3.5: pairs composed with let. This is
                 where ML's printed types grow doubly exponentially. Symbolic closure
                 environments share structure (a DAG), so the printed type grows
                 exponentially with one level, while the closure expression stays
                 constant."
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "id-cast-test L504"
    :expr '(ann
             (let [pair (fn [x] (fn [y] (fn [z] ((z x) y))))]
               (let [x1 (fn [y] ((pair y) y))] (x1 (fn [y] y))))
             [[[Int :-> Int] :-> [[Int :-> Int] :-> [Int :-> Int]]]
              :->
              [Int :-> Int]])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [[[Int :-> Int] :-> [[Int :-> Int] :-> [Int :->
                 Int]]] :-> [Int :-> Int]]. Note in the test: ascribe type x1 (from
                 Mairson 1989)"
    :type-checks? true :diverges? false :fuel 100}

   {:name "id-cast-test L514"
    :expr '(ann
             (let [pair (fn [x y] (fn [z] (z x y)))
                   fst (fn [p] (p (fn [x y] x)))
                   snd (fn [p] (p (fn [x y] y)))]
               (let [x1 #(pair % %)] (x1 1)))
             [[Int Int :-> Any] :-> Any])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [[Int Int :-> Any] :-> Any]. Note in the test:
                 ascribe type x1 (from Mairson 1989), but more Clojurey"
    :type-checks? true :diverges? false :fuel 100}

   {:name "giannini-rocca-term L1715"
    :expr '(ann
             (let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))]
               ((fn [x] (fn [y] ((y (x I)) (x K)))) D))
             [[[Int :-> Int] :-> [[Any :-> [Int :-> [Int :-> Int]]] :-> Int]]
              :->
              Int])
    :explanation "A term from Giannini and Rocca, 'Characterization of typings in
                 polymorphic type discipline', with no higher-order polymorphic type.
                 The checker either finds its type or hits its limit. The test expects
                 the type [[[Int :-> Int] :-> [[Any :-> [Int :-> [Int :-> Int]]] :->
                 Int]] :-> Int]."
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "giannini-rocca-term L1728"
    :expr '(let [I (fn [a] a) K (fn [b] (fn [c] b)) D (fn [d] (d d))]
             (let [GR ((fn [x] (fn [y] ((y (x I)) (x K)))) D)]
               (GR
                 (fn [f]
                   (fn [g]
                     (let [g1 (g 1)] (let [g2 (g1 1)] (inc (g2 (inc (f 1)))))))))))
    :explanation "A term from Giannini and Rocca, 'Characterization of typings in
                 polymorphic type discipline', with no higher-order polymorphic type.
                 The checker either finds its type or hits its limit."
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "id-cast-test L480"
    :expr '(ann
             (let [pair (fn [x] (fn [sel] ((sel x) x)))]
               (let [p1 (fn [x] (pair x)) zero (fn [x] x)]
                 (fn [sel] ((p1 zero) sel))))
             [[[Int :-> Int] :-> [[Int :-> Int] :-> [Int :-> Int]]]
              :->
              [Int :-> Int]])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [[[Int :-> Int] :-> [[Int :-> Int] :-> [Int :->
                 Int]]] :-> [Int :-> Int]]. Note in the test: ascribe type f1"
    :type-checks? true :diverges? false :fuel 100}

   {:name "id-cast-test L550"
    :expr '(ann
             (let [pair (fn [x y] (fn [z] (z x y)))]
               (let [x1 #(pair % %)]
                 (let [x2 #(x1 (x1 %))]
                   (let [x3 #(x2 (x2 %))] (let [x4 #(x3 (x3 %))] (x4 1))))))
             Any)
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type Any. Note in the test: slow"
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "id-cast-test L490"
    :expr '(ann
             ((let [pair (fn [x] (fn [sel] ((sel x) x)))]
                (let [p1 (fn [x] (pair x))]
                  (let [p2 (fn [x] (p1 (p1 x)))]
                    (let [zero (fn [x] x)] (fn [sel] ((p2 zero) sel))))))
               (fn [x] (fn [x] (fn [i] i))))
             [Int :-> Int])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [Int :-> Int]. Note in the test: invoke type p2"
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "id-cast-test L433"
    :expr '(ann
             ((let [pair (fn [x] (fn [f] ((f x) x)))]
                (let [f1 (fn [x] (pair x))]
                  (let [f2 (fn [x] (f1 (f1 x)))] (fn [z] ((f2 (fn [x] x)) z)))))
               (fn [x] (fn [y] (fn [x'] (fn [y'] (fn [i] i))))))
             [Int :-> [Int :-> [Int :-> Int]]])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [Int :-> [Int :-> [Int :-> Int]]]. Note in the test:
                 invoke f2"
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "id-cast-test L531"
    :expr '(ann
             (let [pair (fn [x y] (fn [z] (z x y)))
                   fst (fn [p] (p (fn [x y] x)))
                   snd (fn [p] (p (fn [x y] y)))]
               (let [x1 #(pair % %)] (let [x2 #(x1 (x1 %))] (x2 1))))
             [[[[Int Int :-> Any] :-> Any] [[Int Int :-> Any] :-> Any] :-> Any]
              :->
              Any])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [[[[Int Int :-> Any] :-> Any] [[Int Int :-> Any] :->
                 Any] :-> Any] :-> Any]. Note in the test: ascribe type x2 (from
                 Mairson 1989), but more Clojurey"
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "id-cast-test L319"
    :expr '((let [pair (fn [f] (fn [x] ((f x) x)))]
              (let [f1 (fn [x] (pair x))]
                (let [f2 (fn [x] (f1 (f1 x)))]
                  (let [f3 (fn [x] (f2 (f2 x)))]
                    (let [f4 (fn [x] (f3 (f3 x)))]
                      (fn [z] ((f4 (fn [x] x)) z)))))))
             (fn [x]
               (fn [y]
                 (fn [x'] (fn [y'] (fn [x] (fn [y] (fn [x'] (fn [y'] 1)))))))))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. Note in the
                 test: not exponential like let-polymorphism:
                 https://cs.stackexchange.com/questions/6617/concise-example-of-exponential-cost-of-ml-type-inference
                 # let pair x f = f x x;; # let f1 x = pair x in let f2 x = f1 (f1 x)
                 in let f3 x = f2 (f2 x) in fun z -> f3 (fun x -> x) z;;"
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "id-cast-test L368"
    :expr '((let [pair (fn [x] (fn [f] ((f x) x)))]
              (let [f1 (fn [x] (pair x))]
                (let [f2 (fn [x] (f1 (f1 x)))]
                  (let [f3 (fn [x] (f2 (f2 x)))]
                    (let [f4 (fn [x] (f3 (f3 x)))]
                      (fn [z] ((f4 (fn [x] x)) z)))))))
             (fn [x]
               (fn [y]
                 (fn [x']
                   (fn [y'] (fn [x] (fn [y] (fn [x'] (fn [y'] (fn [i] i))))))))))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. Note in the
                 test: exponential growth in size of printed type"
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "id-cast-test L414"
    :expr '(ann
             ((let [pair (fn [x] (fn [f] ((f x) x)))]
                (let [f1 (fn [x] (pair x))]
                  (let [f2 (fn [x] (f1 (f1 x)))]
                    (let [f3 (fn [x] (f2 (f2 x)))]
                      (fn [z] ((f3 (fn [x] x)) z))))))
               (fn [x']
                 (fn [y'] (fn [x] (fn [y] (fn [x'] (fn [y'] (fn [i] i))))))))
             [Int :-> [Int :-> [Int :-> [Int :-> [Int :-> Int]]]]])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [Int :-> [Int :-> [Int :-> [Int :-> [Int :->
                 Int]]]]]. Note in the test: invoke f3"
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "id-cast-test L623"
    :expr '(let [pair (ann
                        (fn [x y] (fn [z] (z x y)))
                        (All [a b c] [a b :-> [[a b :-> c] :-> c]]))
                 fst (fn [p] (p (fn [x y] x)))
                 snd (fn [p] (p (fn [x y] y)))]
             (let [x1 #(pair % %)]
               (let [x2 #(x1 (x1 %))]
                 (let [x3 #(x2 (x2 %))]
                   (let [x4 #(x3 (x3 %))]
                     (fst (fst (fst (fst (fst (fst (fst (fst (x4 1))))))))))))))
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. Note in the
                 test: x4 with 9 fst's, but with polymorphic annotation on 'pair'"
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "id-cast-test L392"
    :expr '(ann
             ((let [pair (fn [x] (fn [f] ((f x) x)))]
                (let [f1 (fn [x] (pair x))]
                  (let [f2 (fn [x] (f1 (f1 x)))]
                    (let [f3 (fn [x] (f2 (f2 x)))]
                      (let [f4 (fn [x] (f3 (f3 x)))]
                        (fn [z] ((f4 (fn [x] x)) z)))))))
               (fn [x]
                 (fn [y]
                   (fn [x']
                     (fn [y']
                       (fn [x] (fn [y] (fn [x'] (fn [y'] (fn [i] i))))))))))
             [Int
              :->
              [Int :-> [Int :-> [Int :-> [Int :-> [Int :-> [Int :-> Int]]]]]]])
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type [Int :-> [Int :-> [Int :-> [Int :-> [Int :-> [Int :->
                 [Int :-> Int]]]]]]]. Note in the test: add expected type to the
                 expression above, and the huge type goes away. Challenge: how to
                 suggest user what to write and where to get rid of exponential printed
                 type size Also: what is the type of the operator here? Needs more
                 investigation"
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "id-cast-test L650"
    :expr '(ann
             (let [pair (fn [x y] (fn [z] (z x y)))
                   fst (fn [p] (p (fn [x y] x)))
                   snd (fn [p] (p (fn [x y] y)))]
               (let [x1 #(pair % %)]
                 (let [x2 #(x1 (x1 %))]
                   (let [x3 #(x2 (x2 %))]
                     (let [x4 #(x3 (x3 %))]
                       (let [x5 #(x4 (x4 %))]
                         (let [x6 #(x5 (x5 %))]
                           (let [x7 #(x6 (x6 %))]
                             (let [x8 #(x7 (x7 %))]
                               (let [x9 #(x8 (x8 %))]
                                 (let [x10 #(x9 (x9 %))] (x5 1))))))))))))
             Any)
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type Any. Note in the test: checks (x5)"
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "id-cast-test L673"
    :expr '(ann
             (let [pair (fn [x y] (fn [z] (z x y)))
                   fst (fn [p] (p (fn [x y] x)))
                   snd (fn [p] (p (fn [x y] y)))]
               (let [x1 #(pair % %)]
                 (let [x2 #(x1 (x1 %))]
                   (let [x3 #(x2 (x2 %))]
                     (let [x4 #(x3 (x3 %))]
                       (let [x5 #(x4 (x4 %))]
                         (let [x6 #(x5 (x5 %))]
                           (let [x7 #(x6 (x6 %))]
                             (let [x8 #(x7 (x7 %))]
                               (let [x9 #(x8 (x8 %))]
                                 (let [x10 #(x9 (x9 %))] (x6 1))))))))))))
             Any)
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type Any. Note in the test: checks (x6)"
    :type-checks? true :diverges? false :fuel "100+"}

   {:name "id-cast-test L696"
    :expr '(ann
             (let [pair (fn [x y] (fn [z] (z x y)))
                   fst (fn [p] (p (fn [x y] x)))
                   snd (fn [p] (p (fn [x y] y)))]
               (let [x1 #(pair % %)]
                 (let [x2 #(x1 (x1 %))]
                   (let [x3 #(x2 (x2 %))]
                     (let [x4 #(x3 (x3 %))]
                       (let [x5 #(x4 (x4 %))]
                         (let [x6 #(x5 (x5 %))]
                           (let [x7 #(x6 (x6 %))]
                             (let [x8 #(x7 (x7 %))]
                               (let [x9 #(x8 (x8 %))]
                                 (let [x10 #(x9 (x9 %))] (x8 1))))))))))))
             Any)
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type Any. Note in the test: hits fn checking limit (x8)"
    :type-checks? false :diverges? false :fuel "100+"}

   {:name "id-cast-test L719"
    :expr '(ann
             (let [pair (fn [x y] (fn [z] (z x y)))
                   fst (fn [p] (p (fn [x y] x)))
                   snd (fn [p] (p (fn [x y] y)))]
               (let [x1 #(pair % %)]
                 (let [x2 #(x1 (x1 %))]
                   (let [x3 #(x2 (x2 %))]
                     (let [x4 #(x3 (x3 %))]
                       (let [x5 #(x4 (x4 %))]
                         (let [x6 #(x5 (x5 %))]
                           (let [x7 #(x6 (x6 %))]
                             (let [x8 #(x7 (x7 %))]
                               (let [x9 #(x8 (x8 %))]
                                 (let [x10 #(x9 (x9 %))] (x10 1))))))))))))
             Any)
    :explanation "Identity-like functions with type casts and let-polymorphism. Shows
                 that a polymorphic function is instantiated at each use, and the
                 intersection (I a b) and union (U a b) types. Later entries are stress
                 tests from Kanellakis & Mitchell and Mairson's lambda-encoded pairs:
                 the checker's cost and the printed types grow with nesting. 'Checking
                 limit' means the checker gave up rather than run forever. The test
                 expects the type Any. Note in the test: hits fn checking limit (x10)"
    :type-checks? false :diverges? false :fuel "100+"}])
