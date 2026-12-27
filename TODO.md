# TODO

## Spot-check unreduced symbolic closures

**Problem.** A symbolic closure is checked only when it is applied (or when it meets
an expected function type). A closure that is never applied is never checked, so an
error in its body goes unreported. Example: `(fn [x] (inc "s"))` with no expected
type is accepted and returns `(Closure {} (fn [x] (inc "s")))`.

**Test.** `test/lti_model/closure_test.cljc`, `unreduced-closure-spot-check-test`. It
is commented out because it fails. Re-enable it when the fix lands.

**Reference.** Typed Clojure's symbolic-execution guide
(`example-projects/symbolic-guide/test/typed_example/symbolic_guide.clj`, in
`typedclojure-local-dev/main`) says the body of an unreached closure is checked with
its parameter at `t/Nothing`. `#(inc (t/ann-form % t/Nothing))` is given as an example.
Typed Clojure's `check-symbolic-closure` (`typed/clj.checker/src/typed/clj/checker/subtype.cljc`)
checks a closure against an expected type when subtyping needs it. I did not find a
spot check at the end of checking in the code I read.

**Fix.**
1. Give each `Closure` type a call count, incremented each time the closure is applied
   during checking. A closure with count 0 at the end of a top-level form is unreduced.
2. After each top-level form is checked, spot-check every unreduced closure once: check
   its body with each parameter at `Nothing`, and report any error.
3. Do the spot check at the top-level form, not inside `check` for each `fn`, so that a
   closure's applications are counted before it is judged.

**Open questions.**
- *Nested closures.* A closure inside a spot-checked body is itself unreduced unless its
  body reaches it. Spot-check the new closures the same way, but only once each: key the
  visited set by the closure's expression and environment.
- *When to stop.* Stop when no unreduced, unvisited closure remains. That is a fixpoint,
  and it is reached for finite programs. Nothing here guarantees termination.
- *New lambdas that keep appearing* (for example in a Y combinator). Each spot check can
  produce new closures, so the loop may not end. Put a fuel budget on the spot-check
  loop, the same way the checker is already fueled. The examples `ycomb L1048` and
  `self-application L1066` already hit the checking limit; the spot check should not
  change their results.
- *Typed Clojure.* The guide says it spot-checks unreached closures with `Nothing`. I did
  not confirm how it bounds that check, and I did not find a global fuel check in
  `subtype.cljc`. So I can't say whether it is vulnerable to Y-combinator-style growth.
  This needs a read of its call path before we rely on it.
