(ns lti-model.lsp.server
  "The language server for the lti language. It has no transport: it is given a send! that
   writes one LSP message, and a run! that runs a thunk in the background, so the same code
   serves stdio (lti-model.lsp.stdio) and, later, the browser.

   Supported:
     initialize                 replies with the capabilities below
     textDocument/didOpen       keeps the text, and checks its forms
     textDocument/didChange     applies the edits, and checks the forms that are new
     textDocument/didSave       checks the forms again
     textDocument/didClose      forgets the text, and publishes no diagnostics for it
     shutdown

   Each top-level form is type checked on its own, as the REPL checks a submission: in an
   empty environment, without evaluating it. A check's result is cached under the form's
   text, so editing one form re-checks only that form. A form whose text leaves every open
   document has its check interrupted, through the interrupt flag the checker polls.

   Diagnostics: a type error is an Error on the form; the type of a well-typed form is an
   Information note on the form; text that ends inside a form is an Error from its start to
   the end of the text."
  (:require [clojure.string :as str]
            [lti-model.core :as lti]
            [lti-model.lsp.forms :as forms]
            [lti-model.util :as u]))

(def ^:private severity-error 1)
(def ^:private severity-information 3)

(defn- new-lock []
  #?(:clj (Object.) :cljs (js-obj)))

(defn- new-token []
  #?(:clj (Object.) :cljs (js-obj)))

(defn- read-form
  "The form in text, read without evaluating reader macros that run code."
  [text]
  #?(:clj (binding [*read-eval* false] (read-string text))
     :cljs (read-string text)))

(defn check-text
  "Type checks the form written as text, with the interrupt flag (a volatile!, true to stop
   the check). Returns {:type \"Int\"} for a well-typed form, or {:error message}. The
   checker's own output is discarded. Nothing is evaluated."
  [text flag]
  (try
    (let [form (read-form text)
          opts (assoc lti/default-opts :lti-model/interrupt flag)
          r    (volatile! nil)]
      (with-out-str
        (vreset! r (lti/check-form (lti/parse-type '? opts) {} form opts)))
      {:type (pr-str (lti/unparse-type (u/ret-t @r) opts))})
    (catch #?(:clj Throwable :cljs :default) e
      {:error (or (ex-message e) (str e))})))

(defn new-server
  "A server that writes messages with send! and runs checks with run!.
   run! takes a thunk and returns a handle, which await! waits on. It defaults to running the
   thunk on a single background thread of the JVM, or, in the browser, to running it at once.
   check! takes the text of a form and an interrupt flag, and returns a check result. It
   defaults to check-text."
  [{:keys [send! run! check!]}]
  {:send!    send!
   :run!     (or run! #?(:clj (let [ex (java.util.concurrent.Executors/newSingleThreadExecutor
                                         (reify java.util.concurrent.ThreadFactory
                                           (newThread [_ r]
                                             (doto (Thread. ^Runnable r "lti-model-lsp-check")
                                               (.setDaemon true)))))]
                                (fn [thunk] (.submit ex ^Runnable thunk)))
                         :cljs (fn [thunk] (thunk) nil)))
   :check!   (or check! check-text)
   :lock     (new-lock)
   :handles  (atom [])
   :state    (atom {:documents {} :results {} :running {}})})

(defn- locked
  "Runs f holding the server's lock, so that checks publish results one at a time, and each
   publish reflects the state it was made from."
  [srv f]
  #?(:clj (locking (:lock srv) (f))
     :cljs (f)))

(defn- publish! [srv uri diagnostics]
  ((:send! srv) {:jsonrpc "2.0"
                 :method  "textDocument/publishDiagnostics"
                 :params  {:uri uri :diagnostics diagnostics}}))

(defn- diagnostics
  "The diagnostics of the document at uri, from the cached check results of its forms."
  [state uri]
  (let [text             (get-in state [:documents uri])
        {:keys [forms error]} (forms/scan text)
        form-diagnostics (for [f forms
                               :let [r (get-in state [:results (:text f)])]
                               :when r]
                           (let [rng (forms/range-of text (:start f) (:end f))]
                             (if (contains? r :error)
                               {:range rng :severity severity-error
                                :source "lti-model" :message (:error r)}
                               {:range rng :severity severity-information
                                :source "lti-model" :message (:type r)})))
        unfinished       (when error
                           [{:range    (forms/range-of text (:start error) (count text))
                             :severity severity-error
                             :source   "lti-model"
                             :message  "unfinished form: the text ends before it is closed"}])]
    (vec (concat form-diagnostics unfinished))))

(defn- form-texts
  "The texts of the forms of every open document."
  [state]
  (into #{} (mapcat (fn [text] (map :text (:forms (forms/scan text)))))
        (vals (:documents state))))

(defn- docs-containing
  "The uris of the open documents that have a form with this text."
  [state text]
  (for [[uri doc] (:documents state)
        :when (some #(= text (:text %)) (:forms (forms/scan doc)))]
    uri))

(declare finish-check!)

(defn- start-check! [srv text token flag]
  (let [check! (:check! srv)
        handle ((:run! srv)
                (fn []
                  (let [result (try (check! text flag)
                                    (catch #?(:clj Throwable :cljs :default) e
                                      {:error (or (ex-message e) (str e))}))]
                    (finish-check! srv text token result))))]
    (swap! (:handles srv) conj handle)))

(defn- sync!
  "Brings the checks in line with the open documents, and publishes the diagnostics of uris.
   Caller holds the lock. Checks of forms no document has any more are interrupted and
   forgotten. Checks of forms that have no result are started."
  [srv uris]
  (let [st      (:state srv)
        state   @st
        texts   (form-texts state)
        running (:running state)]
    (doseq [[text {:keys [flag]}] running
            :when (not (contains? texts text))]
      (vreset! flag true))
    (let [todo        (remove #(or (contains? (:results state) %)
                                   (contains? running %))
                              texts)
          new-running (into {} (map (fn [text] [text {:token (new-token) :flag (volatile! false)}]))
                            todo)
          kept        (into {} (filter (fn [[text _]] (contains? texts text))) running)]
      (swap! st assoc :running (merge kept new-running))
      (doseq [[text {:keys [token flag]}] new-running]
        (start-check! srv text token flag)))
    (let [state @st]
      (doseq [uri uris
              :when (contains? (:documents state) uri)]
        (publish! srv uri (diagnostics state uri))))))

(defn- finish-check!
  "Stores the result of a check, unless the check was interrupted or forgotten, then publishes
   the diagnostics of every open document that has the form."
  [srv text token result]
  (locked srv
    (fn []
      (when (identical? token (get-in @(:state srv) [:running text :token]))
        (swap! (:state srv)
               (fn [s] (-> s
                           (update :running dissoc text)
                           (assoc-in [:results text] result))))
        (let [state @(:state srv)]
          (doseq [uri (docs-containing state text)]
            (publish! srv uri (diagnostics state uri))))))))

(defn- respond! [srv id result]
  ((:send! srv) {:jsonrpc "2.0" :id id :result result}))

(defn- respond-error! [srv id code message]
  ((:send! srv) {:jsonrpc "2.0" :id id :error {:code code :message message}}))

(defn- text-document-uri [params]
  (get-in params [:textDocument :uri]))

(defn- initialize-result []
  {:capabilities {:textDocumentSync {:openClose true
                                     :change    2
                                     :save      {:includeText false}}}
   :serverInfo   {:name "lti-model"}})

(defn- did-open! [srv params]
  (let [uri  (text-document-uri params)
        text (get-in params [:textDocument :text])]
    (locked srv
      (fn []
        (swap! (:state srv) assoc-in [:documents uri] (str text))
        (sync! srv [uri])))))

(defn- did-change! [srv params]
  (let [uri     (text-document-uri params)
        changes (:contentChanges params)]
    (locked srv
      (fn []
        (when-let [old (get-in @(:state srv) [:documents uri])]
          (let [new-text (reduce forms/apply-change old changes)]
            (swap! (:state srv) assoc-in [:documents uri] new-text)
            (sync! srv [uri])))))))

(defn- did-close! [srv params]
  (let [uri (text-document-uri params)]
    (locked srv
      (fn []
        (swap! (:state srv) update :documents dissoc uri)
        (sync! srv [])
        (publish! srv uri [])))))

(defn handle!
  "Handles one decoded message: a map with :id, :method and :params (keyword keys, as JSON
   decodes them). A request gets its response from send!. A notification gets none. An
   exception in a request becomes an error response; one in a notification is thrown."
  [srv {:keys [id method params]}]
  (cond
    (and (some? id) (= method "initialize"))
    (respond! srv id (initialize-result))

    (and (some? id) (= method "shutdown"))
    (respond! srv id nil)

    (some? id)
    (respond-error! srv id -32601 (str "method not found: " method))

    :else
    (case method
      "textDocument/didOpen"   (did-open! srv params)
      "textDocument/didChange" (did-change! srv params)
      "textDocument/didSave"   (locked srv #(sync! srv [(text-document-uri params)]))
      "textDocument/didClose"  (did-close! srv params)
      nil)))

(defn await!
  "Waits for the checks that are still running, so that their diagnostics are sent."
  [srv]
  (loop []
    (let [hs (locked srv #(let [hs @(:handles srv)]
                            (reset! (:handles srv) [])
                            hs))]
      (when (seq hs)
        (doseq [h hs :when h]
          #?(:clj (deref h)))
        (recur)))))
