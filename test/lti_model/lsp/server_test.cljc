(ns lti-model.lsp.server-test
  (:require [#?(:clj clojure.test :scittle lti-model.testing) :refer :all]
            [lti-model.lsp.server :as server]))

(def uri "file:///doc.lti")

(defn- new-test-server
  "A server whose checks run at once, so each test sees their results. Returns [srv sent checked],
  where checked is the atom of the texts of the forms the checker was asked to check."
  []
  (let [sent    (atom [])
        checked (atom [])
        srv     (server/new-server {:send!  #(swap! sent conj %)
                                    :run!   (fn [thunk] (thunk) nil)
                                    :check! (fn [text flag]
                                              (swap! checked conj text)
                                              (server/check-text text flag))})]
    [srv sent checked]))

(defn- last-diagnostics [sent]
  (-> (last @sent) :params :diagnostics))

(deftest check-text-test
  (testing "a well-typed form gives its type"
    (is (= {:type "Int"} (server/check-text "(inc 1)" (volatile! false)))))
  (testing "a type error comes back as a message"
    (is (contains? (server/check-text "(inc \"x\")" (volatile! false)) :error)))
  (testing "text that is not a form comes back as a message"
    (is (contains? (server/check-text "(inc" (volatile! false)) :error))))

(deftest initialize-test
  (let [[srv sent _] (new-test-server)]
    (server/handle! srv {:id 1 :method "initialize" :params {}})
    (is (= 1 (:id (first @sent))))
    (is (= 2 (get-in (first @sent) [:result :capabilities :textDocumentSync :change])))))

(deftest open-change-close-test
  (let [[srv sent checked] (new-test-server)]
    (testing "opening publishes the type of a good form and the error of a bad one"
      (server/handle! srv {:method "textDocument/didOpen"
                           :params {:textDocument {:uri uri :text "(inc 1)\n(inc \"x\")"}}})
      (let [ds (last-diagnostics sent)]
        (is (= 2 (count ds)))
        (is (= #{3 1} (set (map :severity ds))))
        (is (= 1 (get-in (:range (first (filter #(= 1 (:severity %)) ds))) [:start :line])))))
    (testing "an edit re-checks only the form it changed"
      (reset! checked [])
        (server/handle! srv {:method "textDocument/didChange"
                             :params {:textDocument {:uri uri}
                                      :contentChanges
                                      [{:range {:start {:line 1 :character 0}
                                                :end   {:line 1 :character 9}}
                                        :text "(inc 2)"}]}})
        (is (= ["(inc 2)"] @checked))
        (is (= ["Int" "Int"] (map :message (last-diagnostics sent)))))
    (testing "text that ends inside a form is an error from its start"
      (server/handle! srv {:method "textDocument/didChange"
                           :params {:textDocument {:uri uri}
                                    :contentChanges [{:text "(inc 1)\n[1 2"}]}})
      (let [ds (last-diagnostics sent)]
        (is (= 1 (get-in (last ds) [:range :start :line])))
        (is (= 1 (:severity (last ds))))))
    (testing "closing clears the document's diagnostics"
      (server/handle! srv {:method "textDocument/didClose" :params {:textDocument {:uri uri}}})
      (is (= [] (last-diagnostics sent))))))

(deftest unknown-request-test
  (let [[srv sent _] (new-test-server)]
    (server/handle! srv {:id 7 :method "textDocument/hover" :params {}})
    (is (= -32601 (get-in (last @sent) [:error :code])))))
