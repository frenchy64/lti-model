(ns lti-lsp-demo
  "The demo page for the lti-model language server (web/lsp.html). The form in the text box is
   the document's text. Each button sends one LSP message to the server, as the editor would,
   and the log shows every request the page sends and every message the server sends back."
  (:require [lti-model.lsp.server :as server]))

(def ^:private uri "file:///demo.lti")

;; The server, the next request id, and the document version the page reports.
(defonce ^:private session (atom nil))

(defn- by-id [id] (js/document.getElementById id))

(defn- pretty [x]
  (js/JSON.stringify (clj->js x) nil 2))

(defn- log! [direction label body]
  (let [log   (by-id "log")
        entry (js/document.createElement "div")
        head  (js/document.createElement "div")
        pre   (js/document.createElement "pre")]
    (set! (.-className entry) "entry")
    (set! (.-className head) (str "dir " (name direction)))
    (set! (.-textContent head) label)
    (set! (.-textContent pre) body)
    (.appendChild entry head)
    (.appendChild entry pre)
    (.appendChild log entry)
    (set! (.-scrollTop log) (.-scrollHeight log))))

(defn- send-to-page!
  "The server's send!: each message it writes is logged as a response or notification."
  [msg]
  (let [label (cond
                (contains? msg :id)     (str "← response to id " (:id msg))
                (contains? msg :method) (str "← notification " (:method msg))
                :else                   "← message")]
    (log! :in label (pretty msg))))

(defn- new-session! []
  (reset! session {:server (server/new-server {:send! send-to-page!})
                   :next-id 1
                   :version 1})
  (log! :note "new server" ""))

(defn- current-text []
  (.-value (by-id "form")))

(defn- request
  "A request message, with the next id."
  [method params]
  (let [id (:next-id @session)]
    (swap! session update :next-id inc)
    {:jsonrpc "2.0" :id id :method method :params params}))

(defn- notification [method params]
  {:jsonrpc "2.0" :method method :params params})

(defn- document-id [] {:uri uri})

(defn- build-message
  "The LSP message for one event, from the text box."
  [event]
  (let [text (current-text)]
    (case event
      "initialize" (request "initialize" {:processId nil :rootUri nil :capabilities {}})
      "shutdown"   (request "shutdown" nil)
      "didOpen"    (notification "textDocument/didOpen"
                                 {:textDocument {:uri uri :languageId "lti"
                                                 :version (:version @session) :text text}})
      "didChange"  (do (swap! session update :version inc)
                       (notification "textDocument/didChange"
                                     {:textDocument {:uri uri :version (:version @session)}
                                      :contentChanges [{:text text}]}))
      "didSave"    (notification "textDocument/didSave" {:textDocument (document-id)})
      "didClose"   (notification "textDocument/didClose" {:textDocument (document-id)}))))

(defn- send-event! [event]
  (let [msg (build-message event)]
    (log! :out (str "→ " (:method msg) (when (contains? msg :id) (str " (id " (:id msg) ")")))
          (pretty msg))
    (try
      (server/handle! (:server @session) msg)
      (catch :default e
        (log! :note "server error" (or (ex-message e) (str e)))))))

(defn- wire! []
  (doseq [b (array-seq (js/document.querySelectorAll "button[data-event]"))]
    (.addEventListener b "click"
                       (fn [_] (send-event! (.-event (.-dataset b))))))
  (.addEventListener (by-id "new-server") "click" (fn [_] (new-session!)))
  (.addEventListener (by-id "clear") "click"
                     (fn [_] (set! (.-innerHTML (by-id "log")) ""))))

(new-session!)
(wire!)
