(ns lti-model.repl.run
  "Type checks and evaluates a submitted form, showing the result or the error.
   A check runs on its own thread, so Ctrl-C can interrupt it."
  (:require [clojure.pprint :refer [pprint]]
            [clojure.string :as str]
            [lti-model.core :as lti]
            [lti-model.errors :as errors]
            [lti-model.repl.forms :as forms]
            [lti-model.repl.keys :as keys]
            [lti-model.repl.term :refer [esc colors reset-color]]
            [lti-model.util :as u])
  (:import [java.io StringWriter]
           [java.util.concurrent LinkedBlockingQueue TimeUnit]))

(def type-opts lti/default-opts)

(def show-elab?
  "Whether results show the elaborated form (toggled by :elab)."
  (atom false))

(def last-walk
  "The data flow of the last form that failed with a type error, for :step."
  (atom nil))

(defn check-and-eval
  "Type checks and then evaluates one form. Returns {:type :value :elab} or throws."
  [form]
  (let [r (binding [*out* (StringWriter.)] ; the checker has stray debug prints
            (lti/check-form (lti/parse-type '? type-opts) {} form type-opts))
        t (lti/unparse-type (u/ret-t r) type-opts)
        v (lti/eval-form form)]
    {:type (pr-str t) :elab (u/ret-e r) :value v}))

(defn- check-outcome
  "What to report for a check or evaluation that threw e on form."
  [form e]
  {:error (if (u/type-error? e)
            ; formatting can be interrupted too
            (errors/format-type-error form e)
            (or (ex-message e) (str e)))
   :walk (when (u/type-error? e)
           (try
             (errors/flow-walk form e)
             (catch InterruptedException ie (throw ie))
             (catch Throwable _ nil)))})

(defn run-interruptibly
  "Runs check-and-eval on its own thread, so Ctrl-C (byte 3 on q) can interrupt
   it. Returns {:type :value}, {:error msg}, or {:interrupted true}."
  [^LinkedBlockingQueue q form]
  (let [result (promise)
        worker (Thread.
                 (fn []
                   (deliver result
                            (try
                              (try
                                (check-and-eval form)
                                (catch InterruptedException e
                                  (throw e))
                                (catch Throwable e
                                  (check-outcome form e)))
                              (catch InterruptedException _
                                {:interrupted true})))))]
    (.setDaemon worker true)
    (.start worker)
    (loop []
      (if (realized? result)
        @result
        (let [k (.poll q 50 TimeUnit/MILLISECONDS)]
          (cond
            (nil? k) nil
            (= k 3) (.interrupt worker)
            :else (swap! keys/pending conj k))
          (recur))))))

(defn show-result! [{:keys [type elab value error interrupted walk]}]
  (cond
    interrupted (println (str esc (colors :yellow) "Interrupted." reset-color))
    error (do (doseq [l (str/split-lines error)]
                (println (str esc (colors :red) "  " l reset-color)))
              (when walk
                (println (str esc (colors :dim) "  Type :step to step through the data flow."
                              reset-color))))
    :else (do (println (str esc (colors :cyan) "  : " type reset-color))
              (when @show-elab?
                (doseq [l (str/split-lines (str/trimr (with-out-str (pprint elab))))]
                  (println (str esc (colors :dim) "  elab: " l reset-color))))
              (println (str esc (colors :green) "  => "
                            (if (and (ifn? value) (not (coll? value)))
                              "#<function>"
                              (pr-str value))
                            reset-color))))
  (flush))

(defn eval-text!
  "Evaluates each form in text, stopping at the first error or interrupt."
  [q text]
  (try
    (loop [fs (forms/read-forms text)]
      (when-let [f (first fs)]
        (let [r (run-interruptibly q f)]
          (reset! last-walk (:walk r))
          (show-result! r)
          (when-not (or (:error r) (:interrupted r))
            (recur (rest fs))))))
    (catch Exception e
      (show-result! {:error (or (ex-message e) (str e))}))))
