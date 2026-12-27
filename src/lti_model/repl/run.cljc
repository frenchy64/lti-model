(ns lti-model.repl.run
  "Type checks and evaluates a submitted form, showing the result or the error."
  (:require [clojure.pprint :refer [pprint]]
            [clojure.string :as str]
            [lti-model.core :as lti]
            [lti-model.repl.forms :as forms]
            [lti-model.repl.term :refer [esc colors reset-color]]
            [lti-model.util :as u]
            #?@(:clj [[lti-model.errors :as errors]]))
  #?(:clj (:import [java.io StringWriter])))

(def type-opts lti/default-opts)

(defn new-interrupt-flag
  "A new interrupt flag for one submission: a volatile!, true to stop it."
  []
  (volatile! false))

(defn interrupt!
  "Stops the submission that holds flag, at its next interrupt check."
  [flag]
  (vreset! flag true))

(def show-elab?
  "Whether results show the elaborated form (toggled by :elab)."
  (atom false))

(def last-walk
  "The data flow of the last form that failed with a type error, for :step.
   Only the JVM REPL explains type errors with a data flow."
  (atom nil))

(defn- check-quietly
  "Runs the type checker with its stray debug prints discarded."
  [form opts]
  #?(:clj (binding [*out* (StringWriter.)] ; the checker has stray debug prints
            (lti/check-form (lti/parse-type '? opts) {} form opts))
     :scittle (let [result (volatile! nil)]
                (with-out-str
                  (vreset! result (lti/check-form (lti/parse-type '? opts) {} form opts)))
                @result)))

(defn check-and-eval
  "Type checks and then evaluates one form. Returns {:type :value :elab} or throws."
  [form opts]
  (let [r (check-quietly form opts)
        t (lti/unparse-type (u/ret-t r) opts)
        v (lti/eval-form form opts)]
    {:type (pr-str t) :elab (u/ret-e r) :value v}))

(defn- error-result
  "What to report for a check or evaluation that threw e on form: {:error msg},
   plus :walk (the data flow of a type error, on the JVM)."
  [form e]
  #?(:clj (if (u/type-error? e)
            {:error (errors/format-type-error form e)
             :walk (try
                     (errors/flow-walk form e)
                     (catch InterruptedException ie (throw ie))
                     (catch Throwable _ nil))}
            {:error (or (ex-message e) (str e))})
     :scittle {:error (or (ex-message e) (str e))}))

(defn run-form
  "Checks and evaluates one form, as one submission. flag is its interrupt flag
   (see new-interrupt-flag); a fresh one is used when none is given. Returns
   {:type :value :elab}, or {:error msg} (and :walk for a type error on the JVM)."
  ([form] (run-form form (new-interrupt-flag)))
  ([form flag]
   (try
     (check-and-eval form (assoc type-opts :lti-model/interrupt flag))
     (catch #?(:clj Throwable :scittle :default) e
       (error-result form e)))))

(defn show-result! [{:keys [type elab value error walk]}]
  (cond
    error (do (doseq [l (str/split-lines error)]
                (println (str esc (colors :red) "  " l reset-color)))
              #?(:clj (when walk
                        (println (str esc (colors :dim) "  Type :step to step through the data flow."
                                      reset-color)))))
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
  "Evaluates each form in text, stopping at the first error. Each form is its own
   submission with its own interrupt flag, which is returned by the arity that takes one."
  ([text] (eval-text! text (new-interrupt-flag)))
  ([text flag]
   (try
     (loop [fs (forms/read-forms text)]
       (when-let [f (first fs)]
         (let [r (run-form f flag)]
           (reset! last-walk (:walk r))
           (show-result! r)
           (when-not (:error r)
             (recur (rest fs))))))
     (catch #?(:clj Exception :scittle :default) e
       (show-result! {:error (or (ex-message e) (str e))})))))
