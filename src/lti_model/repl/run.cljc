(ns lti-model.repl.run
  "Type checks and evaluates a submitted form, showing the result or the error."
  (:require [clojure.pprint :refer [pprint]]
            [clojure.string :as str]
            [lti-model.core :as lti]
            [lti-model.repl.forms :as forms]
            [lti-model.repl.term :refer [esc colors reset-color]]
            [lti-model.util :as u])
  #?(:clj (:import [java.io StringWriter])))

(def type-opts lti/default-opts)

(def show-elab?
  "Whether results show the elaborated form (toggled by :elab)."
  (atom false))

(defn- check-quietly
  "Runs the type checker with its stray debug prints discarded."
  [form]
  #?(:clj (binding [*out* (StringWriter.)] ; the checker has stray debug prints
            (lti/check-form (lti/parse-type '? type-opts) {} form type-opts))
     :scittle (let [result (volatile! nil)]
                (with-out-str
                  (vreset! result (lti/check-form (lti/parse-type '? type-opts) {} form type-opts)))
                @result)))

(defn check-and-eval
  "Type checks and then evaluates one form. Returns {:type :value :elab} or throws."
  [form]
  (let [r (check-quietly form)
        t (lti/unparse-type (u/ret-t r) type-opts)
        v (lti/eval-form form)]
    {:type (pr-str t) :elab (u/ret-e r) :value v}))

(defn run-form
  "Checks and evaluates one form. Returns {:type :value :elab}, or {:error msg}."
  [form]
  (try
    (check-and-eval form)
    (catch #?(:clj Throwable :scittle :default) e
      {:error (or (ex-message e) (str e))})))

(defn show-result! [{:keys [type elab value error]}]
  (cond
    error (doseq [l (str/split-lines error)]
            (println (str esc (colors :red) "  " l reset-color)))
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
  "Evaluates each form in text, stopping at the first error."
  [text]
  (try
    (loop [fs (forms/read-forms text)]
      (when-let [f (first fs)]
        (let [r (run-form f)]
          (show-result! r)
          (when-not (:error r)
            (recur (rest fs))))))
    (catch #?(:clj Exception :scittle :default) e
      (show-result! {:error (or (ex-message e) (str e))}))))
