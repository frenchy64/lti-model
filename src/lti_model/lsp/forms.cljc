(ns lti-model.lsp.forms
  "The top-level forms of a document, their positions, and the content changes an LSP client
   sends. Works on text alone, so it runs the same under babashka, the JVM and Scittle.

   Positions are 0-based lines and characters, as LSP has them. Form boundaries are found by
   scanning the characters (as the browser REPL does), so a form can be read on its own and
   its text can be the key a check is cached under.")

(def ^:private delims #{\space \tab \newline \return \, \( \) \[ \] \{ \} \" \;})
(def ^:private whitespace #{\space \tab \newline \return \,})
(def ^:private openers #{\( \[ \{})
(def ^:private closers #{\) \] \}})
(def ^:private prefixes #{\' \` \~ \@ \# \^})

(defn- eof-error []
  (ex-info "EOF while reading" {::eof true}))

(defn- eof-error? [e]
  (true? (::eof (ex-data e))))

(defn- token-end
  "Index just after the bare token whose first character is at j (always taken)."
  [s j]
  (let [n (count s)]
    (loop [k (inc j)]
      (if (or (>= k n) (contains? delims (.charAt ^String s k)))
        (min k n)
        (recur (inc k))))))

(defn- string-end
  "Index just after the string whose body starts at j. Throws at end of text."
  [s j]
  (let [n (count s)]
    (loop [k j]
      (cond (>= k n) (throw (eof-error))
            (= \\ (.charAt ^String s k)) (recur (+ k 2))
            (= \" (.charAt ^String s k)) (inc k)
            :else (recur (inc k))))))

(defn- line-end
  "Index of the newline that ends the line containing j, or the end of the text."
  [s j]
  (let [n (count s)]
    (loop [k j]
      (if (or (>= k n) (= \newline (.charAt ^String s k)))
        k
        (recur (inc k))))))

(defn- bracketed-end
  "Index just after the bracketed form whose opening bracket is at j. Throws at end of text."
  [s j]
  (let [n (count s)]
    (loop [k j, depth 0]
      (if (>= k n)
        (throw (eof-error))
        (let [c (.charAt ^String s k)]
          (cond
            (= c \") (recur (string-end s (inc k)) depth)
            (= c \;) (recur (line-end s k) depth)
            (= c \\) (recur (token-end s (inc k)) depth)
            (contains? openers c) (recur (inc k) (inc depth))
            (contains? closers c) (if (= 1 depth)
                                    (inc k)
                                    (recur (inc k) (dec depth)))
            :else (recur (inc k) depth)))))))

(defn- form-end
  "Index just after the top-level form that starts at i. Throws at end of text."
  [s i]
  (let [n (count s)
        k (loop [k i]
            (if (and (< k n) (contains? prefixes (.charAt ^String s k)))
              (recur (inc k))
              k))]
    (when (>= k n) (throw (eof-error)))
    (let [c (.charAt ^String s k)]
      (cond
        (= c \") (string-end s (inc k))
        (contains? openers c) (bracketed-end s k)
        (= c \\) (token-end s (inc k))
        (contains? closers c) (inc k) ; a stray closer: the check reports it
        :else (token-end s k)))))

(defn- try-form-end
  "form-end, or nil when the text ends inside the form."
  [s i]
  (try
    (form-end s i)
    (catch #?(:clj Exception :cljs :default) e
      (when-not (eof-error? e) (throw e)))))

(defn- split-spans
  "The character spans of the top-level forms in s: {:forms [{:start i :end j}] :error nil}.
   When the text ends inside a form, :error is {:start i} for the start of that form."
  [s]
  (let [n (count s)]
    (loop [i 0, acc []]
      (if (>= i n)
        {:forms acc :error nil}
        (let [c (.charAt ^String s i)]
          (cond
            (contains? whitespace c) (recur (inc i) acc)
            (= c \;) (recur (line-end s i) acc)
            :else (if-let [end (try-form-end s i)]
                    (recur end (conj acc {:start i :end end}))
                    {:forms acc :error {:start i}})))))))

(defn scan
  "The top-level forms of text. Returns {:forms [{:start :end :text}] :error {:start}}, where
   :start and :end are character offsets (:end exclusive) and :error is set when the text ends
   inside a form, at that form's start offset."
  [text]
  (let [{:keys [forms error]} (split-spans text)]
    {:forms (mapv (fn [f] (assoc f :text (subs text (:start f) (:end f)))) forms)
     :error error}))

(defn offset->position
  "The 0-based {:line :character} of the character offset idx in s."
  [s idx]
  (loop [k 0, line 0, line-start 0]
    (if (>= k idx)
      {:line line :character (- idx line-start)}
      (if (= \newline (.charAt ^String s k))
        (recur (inc k) (inc line) (inc k))
        (recur (inc k) line line-start)))))

(defn position->offset
  "The character offset of the 0-based {:line :character} pos in s. Positions past the end
   of the text are clamped to it."
  [s {:keys [line character]}]
  (let [n (count s)]
    (loop [k 0, l 0]
      (if (= l line)
        (min n (+ k character))
        (cond
          (>= k n) n
          (= \newline (.charAt ^String s k)) (recur (inc k) (inc l))
          :else (recur (inc k) l))))))

(defn apply-change
  "Applies one LSP content change to text. A change with a :range replaces that range; a
   change without one replaces the whole text."
  [text change]
  (if-let [rng (:range change)]
    (let [a (position->offset text (:start rng))
          b (position->offset text (:end rng))]
      (str (subs text 0 a) (:text change) (subs text (max a b))))
    (:text change)))

(defn range-of
  "The LSP range of the characters from start (inclusive) to end (exclusive) of text."
  [text start end]
  {:start (offset->position text start)
   :end   (offset->position text end)})
