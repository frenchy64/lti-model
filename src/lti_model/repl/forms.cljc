(ns lti-model.repl.forms
  "Reading the forms in a submission, and deciding whether a submission is finished.")

(def ^:private end-marker ::end)

#?(:scittle
   (do
     ;; Scittle has no PushbackReader, so the forms are found by scanning the text.
     ;; Each top-level form is cut out as a string and then read with read-string.

     (def ^:private delims #{" " "\t" "\n" "\r" "," "(" ")" "[" "]" "{" "}" "\"" ";"})
     (def ^:private whitespace #{" " "\t" "\n" "\r" ","})
     (def ^:private openers #{"(" "[" "{"})
     (def ^:private closers #{")" "]" "}"})
     (def ^:private prefixes #{"'" "`" "~" "@" "#" "^"})

     (defn- eof! []
       (throw (js/Error. "EOF while reading")))

     (defn- token-end
       "Index just after the bare token that starts at j (its first character is always taken)."
       [text j]
       (let [n (count text)]
         (loop [k (inc j)]
           (if (or (>= k n) (contains? delims (nth text k)))
             k
             (recur (inc k))))))

     (defn- string-end
       "Index just after the string whose body starts at j."
       [text j]
       (let [n (count text)]
         (loop [k j]
           (cond (>= k n) (eof!)
                 (= "\\" (nth text k)) (recur (+ k 2))
                 (= "\"" (nth text k)) (inc k)
                 :else (recur (inc k))))))

     (defn- line-end [text j]
       (let [n (count text)]
         (loop [k j]
           (if (or (>= k n) (= "\n" (nth text k))) k (recur (inc k))))))

     (defn- bracketed-end
       "Index just after the bracketed form whose opening bracket is at j."
       [text j]
       (let [n (count text)]
         (loop [k j, depth 0]
           (if (>= k n)
             (eof!)
             (let [c (nth text k)]
               (cond
                 (= c "\"") (recur (string-end text (inc k)) depth)
                 (= c ";") (recur (line-end text k) depth)
                 (= c "\\") (recur (token-end text (inc k)) depth)
                 (contains? openers c) (recur (inc k) (inc depth))
                 (contains? closers c) (if (= 1 depth)
                                         (inc k)
                                         (recur (inc k) (dec depth)))
                 :else (recur (inc k) depth)))))))

     (defn- form-end
       "Index just after the top-level form that starts at i."
       [text i]
       (let [n (count text)
             k (loop [k i]
                 (if (and (< k n) (contains? prefixes (nth text k)))
                   (recur (inc k))
                   k))]
         (when (>= k n) (eof!))
         (let [c (nth text k)]
           (cond
             (= c "\"") (string-end text (inc k))
             (contains? openers c) (bracketed-end text k)
             (= c "\\") (token-end text (inc k))
             (contains? closers c) (inc k) ; stray closer: read-string will report it
             :else (token-end text k)))))

     (defn- split-forms
       "The top-level forms in text, each as a string. Throws \"EOF while reading\"
        when text ends inside a form."
       [text]
       (let [n (count text)]
         (loop [i 0, acc []]
           (if (>= i n)
             acc
             (let [c (nth text i)]
               (if (or (contains? whitespace c) (= ";" c))
                 (recur (if (= ";" c) (line-end text i) (inc i)) acc)
                 (let [end (form-end text i)]
                   (recur end (conj acc (subs text i end))))))))))))

(defn read-forms
  "Reads every form in text, in order. Throws on malformed input."
  [text]
  #?(:clj
     (with-open [rdr (java.io.PushbackReader. (java.io.StringReader. text))]
       (loop [acc []]
         (let [f (read {:eof end-marker} rdr)]
           (if (= f end-marker)
             acc
             (recur (conj acc f))))))
     :scittle
     (mapv read-string (split-forms text))))

(defn complete?
  "True unless the text ends inside an unfinished form (unclosed bracket or string)."
  [text]
  (try
    (read-forms text)
    true
    (catch #?(:clj Exception :scittle :default) e
      (not (re-find #"EOF" (str (ex-message e)))))))
