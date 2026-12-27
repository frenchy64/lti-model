(ns lti-model.lsp.forms-test
  (:require [#?(:clj clojure.test :scittle lti-model.testing) :refer :all]
            [lti-model.lsp.forms :as forms]))

(deftest scan-test
  (testing "top-level forms, with their texts and offsets"
    (let [{:keys [forms error]} (forms/scan "(inc 1)\n; a comment\n[1 2]")]
      (is (nil? error))
      (is (= ["(inc 1)" "[1 2]"] (map :text forms)))
      (is (= [0 20] (map :start forms)))))
  (testing "strings, char literals and escapes do not end a form"
    (is (= ["(a \")\" b)" "\\(" "(c)"]
           (map :text (:forms (forms/scan "(a \")\" b) \\( (c)"))))))
  (testing "text that ends inside a form reports where that form starts"
    (let [{:keys [forms error]} (forms/scan "(inc 1)\n[1 2")]
      (is (= ["(inc 1)"] (map :text forms)))
      (is (= {:start 8} error)))
    (is (= {:start 0} (:error (forms/scan "\"abc"))))))

(deftest positions-test
  (let [text "ab\ncd\n"]
    (is (= {:line 0 :character 1} (forms/offset->position text 1)))
    (is (= {:line 1 :character 0} (forms/offset->position text 3)))
    (is (= 4 (forms/position->offset text {:line 1 :character 1})))
    (is (= (count text) (forms/position->offset text {:line 9 :character 0})))))

(deftest apply-change-test
  (is (= "ab\nXd" (forms/apply-change "ab\ncd"
                                      {:text "X" :range {:start {:line 1 :character 0}
                                                         :end   {:line 1 :character 1}}})))
  (is (= "new" (forms/apply-change "old text" {:text "new"}))))
