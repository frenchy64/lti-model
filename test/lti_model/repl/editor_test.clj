(ns lti-model.repl.editor-test
  (:require [clojure.test :refer :all]
            [lti-model.repl.editor :as ed]))

(deftest layout-test
  (testing "one line, cursor at the end of the text"
    (is (= {:rows ["lti> abc"] :crow 0 :ccol 8}
           (ed/layout "abc" 3 80))))
  (testing "cursor in the middle of the text"
    (is (= {:rows ["lti> abcdef"] :crow 0 :ccol 5}
           (ed/layout "abcdef" 0 80))))
  (testing "lines after the first use the continuation prompt"
    (is (= {:rows ["lti> a" "...> b"] :crow 1 :ccol 6}
           (ed/layout "a\nb" 3 80)))))

(deftest insert-and-backspace-test
  (let [st (-> (ed/new-state 80) (ed/insert "abc") (ed/insert "d"))]
    (is (= {:buf "abcd" :cur 4} (select-keys st [:buf :cur])))
    (testing "insert at the cursor"
      (let [st2 (-> st (assoc :cur 1) (ed/insert "X"))]
        (is (= ["aXbcd" 2] [(:buf st2) (:cur st2)]))))
    (testing "backspace removes the character before the cursor"
      (is (= ["abc" 3] (let [s (ed/backspace st)] [(:buf s) (:cur s)]))))
    (testing "backspace at the start does nothing"
      (let [s (assoc st :cur 0)]
        (is (= s (ed/backspace s)))))))

(deftest delete-at-test
  (is (= {:buf "ac" :cur 1} (select-keys (ed/delete-at {:buf "abc" :cur 1}) [:buf :cur])))
  (is (= {:buf "abc" :cur 3} (select-keys (ed/delete-at {:buf "abc" :cur 3}) [:buf :cur]))))

(deftest kill-word-back-test
  (testing "removes the word before the cursor"
    (is (= ["foo " 4] (let [s (ed/kill-word-back {:buf "foo bar" :cur 7})] [(:buf s) (:cur s)]))))
  (testing "skips trailing non-word characters first, as Emacs does"
    (is (= ["foo " 4] (let [s (ed/kill-word-back {:buf "foo bar  " :cur 9})] [(:buf s) (:cur s)]))))
  (testing "from the start of the text, does nothing"
    (is (= ["foo" 0] (let [s (ed/kill-word-back {:buf "foo" :cur 0})] [(:buf s) (:cur s)])))))

(deftest insert-template-test
  (testing "the cursor lands on the | marker"
    (is (= ["(app inc 1)" 5]
           (let [s (ed/insert-template {:buf "" :cur 0} "(app |inc 1)")] [(:buf s) (:cur s)]))))
  (testing "text after the cursor is kept"
    (is (= ["(x (app inc 1))" 8]
           (let [s (ed/insert-template {:buf "(x )" :cur 3} "(app |inc 1)")] [(:buf s) (:cur s)])))))
