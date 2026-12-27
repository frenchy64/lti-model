(ns lti-model.interrupt-flag-test
  (:require [#?(:clj clojure.test :scittle lti-model.testing) :refer :all]
            [lti-model.core :as lti]
            [lti-model.repl.run :as run]
            [lti-model.util :as u]))

;; Each submission has its own interrupt flag, a volatile! in its opts. Setting the
;; flag to true stops that submission at its next check. Here the flag is set
;; before the work starts, since Scittle cannot run anything else while a check is
;; in progress.

(deftest flag-stops-the-checker
  (let [flag (volatile! true)
        opts (assoc lti/default-opts :lti-model/interrupt flag)]
    (is (thrown? Throwable (lti/check-form (lti/parse-type '? opts) {} '(inc 1) opts)))
    (vreset! flag false)
    (is (= 'Int (lti/unparse-type (u/ret-t (lti/check-form (lti/parse-type '? opts) {} '(inc 1) opts)) opts)))))

(deftest flags-belong-to-their-submission
  (let [stopped (run/new-interrupt-flag)
        other (run/new-interrupt-flag)]
    (run/interrupt! stopped)
    (is (= "Type checking interrupted" (:error (run/run-form '(inc 1) stopped))))
    (is (= 2 (:value (run/run-form '(inc 1) other))))
    (is (= 2 (:value (run/run-form '(inc 1)))))))

;; The ops check the flag of the opts they are evaluated with. Calling eval-form
;; directly skips the checker, so the ops' own checks are what stop it.
(deftest flag-stops-the-ops
  (let [flag (volatile! true)
        opts (assoc lti/default-opts :lti-model/interrupt flag)]
    (is (thrown? Throwable (lti/eval-form '(app inc 1) opts)))
    (is (thrown? Throwable (lti/eval-form '(ann 1 Int) opts)))
    (vreset! flag false)
    (is (= 2 (lti/eval-form '(app inc 1) opts)))
    (is (= 1 (lti/eval-form '(ann 1 Int) opts)))))
