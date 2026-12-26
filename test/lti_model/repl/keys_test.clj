(ns lti-model.repl.keys-test
  (:require [clojure.test :refer :all]
            [lti-model.repl.keys :as keys])
  (:import [java.io ByteArrayInputStream]
           [java.util.concurrent LinkedBlockingQueue]))

(defn- queue-of [& bytes]
  (let [q (LinkedBlockingQueue.)]
    (doseq [b bytes] (.put q (int b)))
    q))

(defn- keys-of
  "The key tokens for the given bytes, read until the queue is empty."
  [& bytes]
  (let [q (apply queue-of bytes)]
    (loop [acc []]
      (if (.isEmpty q)
        acc
        (recur (conj acc (keys/read-key q)))))))

(use-fixtures :each
  (fn [f]
    (reset! keys/pending clojure.lang.PersistentQueue/EMPTY)
    (f)
    (reset! keys/pending clojure.lang.PersistentQueue/EMPTY)))

(deftest read-key-test
  (is (= [[:char "a"]] (keys-of 97)))
  (is (= [[:enter]] (keys-of 13)))
  (is (= [[:ctrl-c]] (keys-of 3)))
  (is (= [[:backspace]] (keys-of 127)))
  (is (= [[:kill-word-back]] (keys-of 23)))
  (testing "arrow keys and the delete key are CSI sequences"
    (is (= [[:up]] (keys-of 27 91 65)))
    (is (= [[:left]] (keys-of 27 91 68)))
    (is (= [[:delete]] (keys-of 27 91 51 126))))
  (testing "ESC followed by a letter is an Alt key"
    (is (= [[:alt \x]] (keys-of 27 120))))
  (testing "multi-byte UTF-8 characters are one key"
    (is (= [[:char "é"]] (keys-of 0xC3 0xA9))))
  (testing "a control byte we do not bind is ignored"
    (is (= [[:ignore]] (keys-of 7)))))

(deftest pending-bytes-come-first-test
  (swap! keys/pending conj 97)
  (is (= [[:char "a"] [:char "b"]] (keys-of 98)) "the pending byte is read before the queue"))

(deftest start-reader-test
  (let [q (keys/start-reader! (ByteArrayInputStream. (byte-array [97 98])))]
    (is (= 97 (.take q)))
    (is (= 98 (.take q)))
    (is (= keys/eof-marker (.take q)) "end of input is marked on the queue")))
