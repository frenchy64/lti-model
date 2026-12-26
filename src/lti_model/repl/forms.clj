(ns lti-model.repl.forms
  "Reading the forms in a submission, and deciding whether a submission is finished.")

(def ^:private end-marker ::end)

(defn read-forms
  "Reads every form in text, in order. Throws on malformed input."
  [text]
  (with-open [rdr (java.io.PushbackReader. (java.io.StringReader. text))]
    (loop [acc []]
      (let [f (read {:eof end-marker} rdr)]
        (if (= f end-marker)
          acc
          (recur (conj acc f)))))))

(defn complete?
  "True unless the text ends inside an unfinished form (unclosed bracket or string)."
  [text]
  (try
    (read-forms text)
    true
    (catch Exception e
      (not (re-find #"EOF" (str (ex-message e)))))))
