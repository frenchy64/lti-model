(ns lti-model.repl.keys
  "Reads keys from the terminal. A reader thread moves bytes from stdin into a
   queue, so the main thread can watch for Ctrl-C while a form is being checked
   or evaluated."
  (:import [java.util.concurrent LinkedBlockingQueue TimeUnit]))

(def eof-marker ::eof)

(defn start-reader!
  "Starts a daemon thread copying bytes from in into a new queue. The queue
   gets eof-marker at end of input."
  (^LinkedBlockingQueue [] (start-reader! System/in))
  (^LinkedBlockingQueue [in]
   (let [q (LinkedBlockingQueue.)]
     (doto (Thread. (fn []
                      (loop []
                        (let [b (.read ^java.io.InputStream in)]
                          (if (neg? b)
                            (.put q eof-marker)
                            (do (.put q b) (recur)))))))
       (.setDaemon true)
       (.start))
     q)))

;; Bytes read while a form is running (other than Ctrl-C) wait here, in order,
;; for the next prompt. Only the main thread consumes them.
(def pending (atom clojure.lang.PersistentQueue/EMPTY))

(defn take-raw
  "Next byte, blocking. Pending bytes come first."
  [^LinkedBlockingQueue q]
  (let [p @pending]
    (if (seq p)
      (do (reset! pending (pop p)) (peek p))
      (.take q))))

(defn poll-ms
  "Next byte, waiting at most ms milliseconds (nil on timeout). Pending bytes come first."
  [^LinkedBlockingQueue q ms]
  (let [p @pending]
    (if (seq p)
      (do (reset! pending (pop p)) (peek p))
      (.poll q ms TimeUnit/MILLISECONDS))))

(defn read-utf8
  "Decodes the UTF-8 character whose first byte is b, reading its continuation bytes from q."
  [q b]
  (if (< b 0x80)
    (str (char b))
    (let [n (cond (< b 0xE0) 2 (< b 0xF0) 3 :else 4)
          more (take-while number? (take (dec n) (repeatedly #(poll-ms q 30))))]
      (String. (byte-array (map unchecked-byte (cons b more))) "UTF-8"))))

(defn csi-token [params final]
  (case final
    \A [:up] \B [:down] \C [:right] \D [:left] \H [:home] \F [:end]
    \~ (case params
         "1" [:home] "7" [:home] "4" [:end] "8" [:end] "3" [:delete]
         [:ignore])
    [:ignore]))

(defn read-csi [^LinkedBlockingQueue q]
  (loop [params ""]
    (let [b (poll-ms q 30)]
      (cond
        (or (nil? b) (= b eof-marker)) [:ignore]
        (<= 0x40 b 0x7e) (csi-token params (char b))
        :else (recur (str params (char b)))))))

(defn read-key
  "Blocks for the next key and returns a token such as [:char \"a\"], [:enter],
   [:alt \\a], [:ctrl-c] or [:eof]."
  [^LinkedBlockingQueue q]
  (let [b (take-raw q)]
    (cond
      (= b eof-marker) [:eof]
      (= b 27) (let [b2 (poll-ms q 30)]
                 (cond
                   (nil? b2) [:ignore]
                   (= b2 eof-marker) [:eof]
                   (#{91 79} b2) (read-csi q)      ; ESC [ or ESC O
                   :else [:alt (char b2)]))
      (#{10 13} b) [:enter]
      (#{8 127} b) [:backspace]
      (= b 3) [:ctrl-c]
      (= b 4) [:ctrl-d]
      (= b 1) [:home]
      (= b 5) [:end]
      (= b 21) [:kill-to-start]
      (= b 2) [:left]                 ; C-b
      (= b 6) [:right]                ; C-f
      (= b 23) [:kill-word-back]      ; C-w
      (= b 16) [:up]                  ; C-p
      (= b 14) [:down]                ; C-n
      (< b 32) [:ignore]
      :else [:char (read-utf8 q b)])))
