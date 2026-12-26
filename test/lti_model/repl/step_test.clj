(ns lti-model.repl.step-test
  (:require [clojure.test :refer :all]
            [lti-model.repl.keys :as keys]
            [lti-model.repl.run :as run]
            [lti-model.repl.step :as step]
            [lti-model.repl.term :as term])
  (:import [java.util.concurrent LinkedBlockingQueue]))

(use-fixtures :each
  (fn [f]
    (reset! keys/pending clojure.lang.PersistentQueue/EMPTY)
    (f)
    (reset! keys/pending clojure.lang.PersistentQueue/EMPTY)))

(defn- keyed [& chars]
  (let [q (LinkedBlockingQueue.)]
    (doseq [c chars] (.put q (int c)))
    q))

(deftest render-segments-test
  (is (= (str "a" term/esc "[7mb" term/esc "[27m" "c")
         (step/render-segments [{:text "a" :marked? false}
                                {:text "b" :marked? true}
                                {:text "c" :marked? false}]))))

(deftest step-through-test
  (let [walk (:walk (run/run-interruptibly (LinkedBlockingQueue.) '(app inc "x")))]
    (testing "the walk has more than one step"
      (is (some? walk)))
    (testing "the step line says how many steps there are"
      (let [out (with-out-str (step/step-through! (keyed \q) walk))]
        (is (re-find #"Data flow step 1 of 4" out))))
    (testing "right moves on, and q leaves"
      (let [out (with-out-str (step/step-through! (keyed \n \q) walk))]
        (is (re-find #"Data flow step 2 of 4" out))))
    (testing "left at the first step stays there"
      (let [out (with-out-str (step/step-through! (keyed \p \q) walk))]
        (is (re-find #"Data flow step 1 of" out))
        (is (not (re-find #"Data flow step 2 of" out)))))))
