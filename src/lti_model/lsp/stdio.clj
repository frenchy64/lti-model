(ns lti-model.lsp.stdio
  "Runs the language server over stdin and stdout, with LSP's Content-Length framing and JSON.
   Runs under babashka (script/lti-lsp) and on the JVM (clojure -M -m lti-model.lsp.stdio).

   Logs go to stderr. Only framed messages go to stdout."
  (:require [cheshire.core :as json]
            [clojure.string :as str]
            [lti-model.lsp.server :as server])
  (:import [java.io BufferedInputStream BufferedOutputStream EOFException InputStream OutputStream]))

(def ^:private content-length-header "Content-Length:")

(defn- log! [line]
  (binding [*out* *err*]
    (println "lti-model lsp:" line)))

(defn- read-header-line
  "Reads one header line, without its CR LF. Nil at end of input."
  [^InputStream in]
  (let [sb (StringBuilder.)]
    (loop []
      (let [c (.read in)]
        (cond
          (= c -1) nil
          (= c 10) (str sb)
          (= c 13) (recur)
          :else (do (.append sb (char c)) (recur)))))))

(defn- read-body
  "Reads exactly n bytes, which are UTF-8 text."
  [^InputStream in n]
  (let [buf (byte-array n)]
    (loop [off 0]
      (if (< off n)
        (let [r (.read in buf off (- n off))]
          (if (neg? r)
            (throw (EOFException. "input ended inside a message body"))
            (recur (+ off r))))
        (String. buf "UTF-8")))))

(defn read-message
  "Reads one framed message and decodes its JSON, with keyword keys. Nil at end of input."
  [^InputStream in]
  (loop [len nil]
    (let [line (read-header-line in)]
      (cond
        (nil? line) nil
        (= line "") (if len
                      (json/parse-string (read-body in len) true)
                      (recur nil))
        (str/starts-with? line content-length-header)
        (recur (Long/parseLong (str/trim (subs line (count content-length-header)))))
        :else (recur len)))))

(defn write-message!
  "Frames and writes one message, then flushes. Writers share the lock."
  [^OutputStream out lock msg]
  (let [body (.getBytes ^String (json/generate-string msg) "UTF-8")
        head (.getBytes (str "Content-Length: " (alength body) "\r\n\r\n") "UTF-8")]
    (locking lock
      (.write out head)
      (.write out body)
      (.flush out))))

(defn serve!
  "Serves one client on the input and output streams until it sends exit or closes the input,
   then waits for the checks still running, so their diagnostics are sent. Used by -main on
   stdio, and by lti-model.lsp.nrepl on a socket."
  [^InputStream in-stream ^OutputStream out-stream]
  (let [in   (BufferedInputStream. in-stream)
        out  (BufferedOutputStream. out-stream)
        lock (Object.)
        srv  (server/new-server {:send! #(write-message! out lock %)})]
    (loop []
      (when-let [msg (read-message in)]
        (when-not (= "exit" (:method msg))
          (try
            (server/handle! srv msg)
            (catch Throwable e
              (log! (str "failed: " (:method msg) ": " (or (ex-message e) e)))
              (when-let [id (:id msg)]
                (write-message! out lock {:jsonrpc "2.0" :id id
                                          :error {:code -32603
                                                  :message (str (:method msg) " failed")}}))))
          (recur))))
    (server/await! srv)
    (.flush out)))

(defn -main
  "Serves the language server on stdin and stdout (see serve!)."
  [& _args]
  (serve! System/in System/out))
