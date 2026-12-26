(ns lti-model.repl.history-test
  (:require [clojure.test :refer :all]
            [lti-model.repl.history :as history])
  (:import [java.io File]))

(defn- temp-file []
  (doto (File/createTempFile "lti-repl-history" ".edn")
    (.deleteOnExit)
    (.delete)))

(deftest load-history-test
  (testing "a missing file is an empty history"
    (is (= [] (history/load-history (str (temp-file))))))
  (testing "submissions come back in the order saved, including multi-line ones"
    (let [f (temp-file)]
      (history/save-history! (str f) "(inc 1)")
      (history/save-history! (str f) "(let [x 1]\n  x)")
      (is (= ["(inc 1)" "(let [x 1]\n  x)"] (history/load-history (str f))))))
  (testing "lines that are not strings are skipped"
    (let [f (temp-file)]
      (spit f "(inc 1)\n\"ok\"\n:not-a-string\n")
      (is (= ["ok"] (history/load-history (str f)))))))
