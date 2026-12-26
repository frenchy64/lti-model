; Human-readable reports for type errors raised by the checker.
;
; A report has a headline saying what went wrong, the source form with a caret
; under the innermost subexpression being checked, and the types involved.
(ns lti-model.errors
  (:require [clojure.string :as str]
            [lti-model.flow :as flow]
            [lti-model.util :as u]))

(def ^:private wild-str "?")

(defn- delimiter? [c]
  (or (nil? c) (Character/isWhitespace (char c)) (contains? #{\( \) \[ \] \{ \}} c)))

(defn- first-line [s]
  (first (str/split-lines (or s ""))))

(defn- headline [ex data]
  (let [{::u/keys [function actual expected]} data]
    (cond
      function
      (str "Could not apply a function of type " function " to these arguments.")

      (and actual expected)
      (str "This expression has type " actual ", but the surrounding expression expects "
           expected ".")

      :else (first-line (ex-message ex)))))

(defn- token-index
  "Index of the first occurrence of `part` in `src` that is not inside a longer token."
  [src part]
  (loop [from 0]
    (u/check-interrupt!)
    (when-let [i (str/index-of src part from)]
      (let [before (when (pos? i) (.charAt ^String src (dec i)))
            after-i (+ i (count part))
            after (when (< after-i (count src)) (.charAt ^String src after-i))]
        (if (and (delimiter? before) (delimiter? after))
          i
          (recur (inc i)))))))

(defn- caret-lines
  "The source form with a line of carets under `loc`, or nil if loc is not found in it."
  [top loc]
  (let [src (pr-str top)
        part (pr-str loc)
        idx (or (token-index src part) (str/index-of src part))]
    (when idx
      [src (str (str/join (repeat idx \space))
                (str/join (repeat (count part) \^)))])))

(defn- details
  [{::u/keys [function arguments expected actual]}]
  (concat
    (when function
      (concat
        [(str "Function: " function)]
        (when (seq arguments)
          (cons "Arguments:"
                (for [[form t] arguments]
                  (str "  " (pr-str form) " : " t))))))
    (when (and expected (not actual) (not= wild-str (str expected)))
      [(str "Expected: " expected)])))

(defn- flow-lines
  "The data flow diagram for a failed application of a polymorphic function, or nil."
  [data]
  (let [{::u/keys [function arguments expected]} data]
    (when (and function (seq arguments))
      (when-let [d (flow/data-flow-diagram function (map second arguments)
                                           (when-not (= '? expected) expected))]
        (into ["" "Data flow:"] (str/split-lines (flow/render-data-flow d)))))))

(defn- span-of
  "[start end) of the printed form `form` in `src`, or nil if it is not there."
  [src form]
  (let [part (pr-str form)
        i (or (token-index src part) (str/index-of src part))]
    (when i [i (+ i (count part))])))

(defn flow-walk
  "A step-through of the data flow of the failed application in the type error `ex`,
   raised while checking the top-level form `top`. Returns
     {:src String, :expected String or nil, :steps [{:flow flow-map, :spans [[start end] ...],
                                                     :into walk-or-nil}]}
   `:into` is a nested walk for a step whose value has its own data flow; it is
   nil when there is none.
   where each step is one flow of the diagram, in order, and the spans are the
   parts of `src` that step concerns: an `arg N` flow the Nth argument, a `result`
   flow the application being checked, and a type variable's flow the arguments
   whose types mention it. Returns nil when there is no diagram or no flows."
  [top ex]
  (u/check-interrupt!)
  (let [data (ex-data ex)
        {::u/keys [function arguments expected]} data
        loc (::u/loc data)
        arguments (vec arguments)]
    (when (and function (seq arguments))
      (when-let [d (flow/data-flow-diagram function (map second arguments)
                                           (when-not (= '? expected) expected))]
        (when (seq (:flows d))
          (let [src (pr-str top)
                arg-span (fn [i]
                           (when (< -1 i (count arguments))
                             (span-of src (first (nth arguments i)))))
                arg-nums (fn [num]
                           (set (for [a (:atoms d) :when (and (= :arg (:role a)) (= num (:num a)))]
                                  (dec (:arg a)))))
                spans-of (fn [{:keys [from to label]}]
                           (if-let [[_ n] (re-matches #"arg (\d+)" label)]
                             [(arg-span (dec (parse-long n)))]
                             (if (= "result" label)
                               [(when loc (span-of src loc))]
                               (map arg-span (sort (into (arg-nums from) (arg-nums to)))))))]
            {:src src
             :expected (when (and expected (not= '? expected)) (str expected))
             ; the signature, arguments and expected type as text, with each atom's extent
             ; and flow number: {:title :text :marks [{:start :end :num}]}
             :shapes (:shapes d)
             :steps (vec (for [f (:flows d)]
                           {:flow f
                            :spans (vec (remove nil? (spans-of f)))}))}))))))

(defn segments
  "The text `s` cut into consecutive pieces [{:text :marked?}], where marked? says
   whether the piece lies inside one of the [start end) `spans`."
  [s spans]
  (let [marked (reduce (fn [m [start end]] (into m (range start end))) #{} spans)]
    (vec (for [idxs (partition-by #(contains? marked %) (range (count s)))]
           {:text (subs s (first idxs) (inc (last idxs)))
            :marked? (contains? marked (first idxs))}))))

(defn step-frame
  "The data for showing step `i` (0-based) of the walk `w` from flow-walk:
     {:index i :count n
      :source  [segment ...]          the source, with the step's spans marked
      :shapes  [{:title :segments}]   each signature/argument/expected text, with the
                                      atoms of this step's flow marked
      :flows   [{:current? :text}]    every flow in order, the step's one flow current}
   A segment is as returned by segments."
  [{:keys [src shapes steps]} i]
  (let [{:keys [flow spans]} (nth steps i)
        active #{(:from flow) (:to flow)}
        ; a variable's flow starts at its input occurrence, so its output occurrence in the
        ; signature is not highlighted until a later flow reaches it
        var-flow? (= :tvar (:dir flow))]
    {:index i
     :count (count steps)
     :source (segments src spans)
     :shapes (vec (for [{:keys [title role text marks]} shapes
                        :let [act (filter #(active (:num %)) marks)
                              ; the input occurrence is in this shape: the output is left out
                              out-left-out? (and var-flow? (= :signature role)
                                                 (some #(= :- (:pol %)) act))]]
                    {:title title
                     :segments (segments text (for [m act
                                                    :when (not (and out-left-out? (= :+ (:pol m))))]
                                                [(:start m) (:end m)]))}))
     :flows (vec (for [[j s] (map-indexed vector steps)]
                   {:current? (= j i) :text (flow/flow-line (:flow s))}))}))

(defn- contains-form? [tree f]
  (boolean (some #(= f %) (tree-seq coll? seq tree))))

(defn- lambda-call
  "For ((fn [p ...] body) a ...) or (app (fn [p ...] body) a ...): {:fn fn-form :args args}."
  [f]
  (when (seq? f)
    (let [[op & args] f]
      (cond
        (and (seq? op) (= 'fn (first op))) {:fn op :args args}
        (and (= 'app op) (seq? (first args)) (= 'fn (first (first args))))
        {:fn (first args) :args (rest args)}))))

(defn- scoped-forms
  "Every subform of form as {:form f :env env}, where env maps each name in scope at f
   to the value a let bound it to, or to nil for a name a fn parameter binds. let
   bindings are sequential: each value sees the bindings before it."
  ([form] (scoped-forms form {}))
  ([form env]
   (cond
     (and (seq? form) (= 'let (first form)) (vector? (second form)))
     (let [[_ bindings & body] form
           [env' out] (reduce (fn [[e out] [b v]]
                                [(assoc e b v) (into out (scoped-forms v e))])
                              [env []] (partition 2 bindings))]
       (into [{:form form :env env}]
             (concat out (mapcat #(scoped-forms % env') body))))

     (and (seq? form) (= 'fn (first form)) (vector? (second form)))
     (let [[_ params & body] form
           env' (reduce #(assoc %1 %2 nil) env (filter symbol? params))]
       (into [{:form form :env env}] (mapcat #(scoped-forms % env') body)))

     (seq? form) (into [{:form form :env env}] (mapcat #(scoped-forms % env) form))
     (vector? form) (into [{:form form :env env}] (mapcat #(scoped-forms % env) form))
     :else [])))

(defn- applications
  "Every application in top as [fn-form args]: a lambda applied directly, and a call
   (f a ...) of a name whose binding in scope at the call is a lambda."
  [top]
  (for [{:keys [form env]} (scoped-forms top)
        :let [direct (lambda-call form)
              head (when (and (seq? form) (symbol? (first form)))
                     (get env (first form)))]
        :when (or direct (and (seq? head) (= 'fn (first head))))]
    (if direct
      [(:fn direct) (:args direct)]
      [head (rest form)])))

(defn- origin-of
  "The argument form passed to the parameter `sym` of a lambda whose body contains
   `loc`, as {:arg form}, or nil. Found in the source, so the checker need not track it."
  [top sym loc]
  (first
    (for [[lam args] (applications top)
          :let [[_ params & body] lam
                i (when (vector? params) (.indexOf ^java.util.List params sym))]
          :when (and i (>= i 0) (< i (count args))
                     (some #(contains-form? % loc) body))]
      {:arg (nth args i)})))

(defn- origin-chain
  "Follows the parameter `sym` outwards through enclosing lambdas whose arguments are
   themselves parameters, until a form that is not a parameter. Returns {:arg form
   :path [params]} with the parameters passed through, innermost first, or nil."
  [top sym loc]
  (loop [sym sym path []]
    (when-let [{arg :arg} (origin-of top sym loc)]
      (let [path (conj path sym)]
        (if (and (symbol? arg) (not (some #{arg} path)))
          (recur arg path)
          {:arg arg :path path})))))

(defn- last-span
  "[start end) of the last whole-token occurrence of the printed `form` in `src`, or nil.
   For a symbol the last occurrence is the use, when the symbol is also a parameter."
  [src form]
  (let [part (pr-str form)
        ok? (fn [i]
              (and (or (zero? i) (delimiter? (.charAt ^String src (dec i))))
                   (let [j (+ i (count part))]
                     (or (>= j (count src)) (delimiter? (.charAt ^String src j))))))
        starts (loop [from 0 acc []]
                 (if-let [i (str/index-of src part from)]
                   (recur (inc i) (cond-> acc (ok? i) (conj i)))
                   acc))]
    (when-let [i (peek starts)]
      [i (+ i (count part))])))

(defn- mark-lines
  "A caret line under each marked form, ending with its number. A mark may give its
   own :span instead of being found by its form."
  [src marks]
  (for [{:keys [form n span]} marks
        :let [[s e] (or span (span-of src form))]
        :when s]
    (str (apply str (repeat (+ 2 s) \space))
         (apply str (repeat (- e s) \^))
         " [" n "]")))

(defn- application-report
  "Lines saying what was passed to what in a failed application: the source with a
   numbered caret line under each form it mentions, then one numbered sentence per form.
   Returns nil unless the failure is an application with arguments."
  [top loc data]
  (let [{::u/keys [function arguments]} data]
    (when (and function (seq? loc) (seq arguments))
      (let [src (pr-str top)
            head (first loc)
            numbered (vec (map-indexed
                            (fn [k [i [af aT]]]
                              (let [origin (when (symbol? af) (origin-chain top af loc))]
                                {:n (inc k) :i i :af af :aT aT
                                 :form (if origin (:arg origin) af)
                                 :path (:path origin)
                                 :origin? (boolean origin)}))
                            (map-indexed vector arguments)))
            loc-n (inc (count numbered))
            prose (concat
                    (for [{:keys [n form af aT i path origin?]} numbered]
                      (if origin?
                        (str "[" n "] " (pr-str form) " is passed to a function as "
                             (str/join ", then as " (reverse path))
                             ", which has type " aT ".")
                        (str "[" n "] " (pr-str af) " is passed to " (pr-str head)
                             " as argument " (inc i) ", which has type " aT ".")))
                    [(str "[" loc-n "] " (pr-str loc) " applies " (pr-str head)
                          " (of type " (str function) ") to "
                          (str/join ", " (map pr-str (rest loc))) ".")])
            marks (concat (for [{:keys [n form]} numbered] {:form form :n n})
                          [{:form loc :n loc-n}])]
        (concat [(str "  " src)]
                (mark-lines src marks)
                [""]
                (map #(str "  " %) prose))))))

(defn- annotation-type
  "The type T of the outermost (ann e T) whose e contains loc, or nil."
  [top loc]
  (first (for [f (tree-seq seq? seq top)
               :when (and (seq? f) (= 'ann (first f)) (= 3 (count f))
                          (contains-form? (second f) loc))]
           (nth f 2))))

(defn- mismatch-report
  "Lines linking the two places in a type mismatch: the annotation's expected type, and
   the form whose actual type is wrong, with the form its value came from when it is a
   parameter. Numbered labels refer to each other in the prose. Returns nil unless the
   failure is a mismatch with a location."
  [top loc data]
  (let [{::u/keys [actual expected]} data]
    (when (and actual expected loc (not (::u/function data)))
      (let [src (pr-str top)
            ann-t (annotation-type top loc)
            origin (when (symbol? loc) (origin-chain top loc loc))
            ann-n (when ann-t 1)
            origin-n (when origin (inc (or ann-n 0)))
            loc-n (+ 1 (or ann-n 0) (if origin 1 0))
            expected-text (if ann-t
                            (str "[" ann-n "] " (pr-str ann-t) " is the expected type, from the annotation.")
                            nil)
            numbered (concat
                       (when ann-t [{:form ann-t :n ann-n :span (span-of src ann-t)}])
                       (when origin [{:form (:arg origin) :n origin-n}])
                       [{:form loc :n loc-n :span (last-span src loc)}])
            prose (concat
                    (when expected-text [expected-text])
                    (when origin
                      [(str "[" origin-n "] " (pr-str (:arg origin))
                            " is passed to a function as "
                            (str/join ", then as " (reverse (:path origin)))
                            ", which has type " actual ".")])
                    [(str "[" loc-n "] " (pr-str loc) " has type " actual
                          (if ann-t
                            (str ", but [" ann-n "] expects " expected ".")
                            (str ", but the surrounding expression expects " expected ".")))])]
        (concat [(str "  " src)]
                (mark-lines src numbered)
                [""]
                (map #(str "  " %) prose))))))

(defn- invoke-report
  "Lines for a call of a value that is not a function: the binding the callee's name
   refers to in scope at the call, and the call itself. Returns nil unless the failure
   is such a call."
  [top loc data]
  (let [{::u/keys [callee]} data]
    (when (and callee (seq? loc) (symbol? (first loc)))
      (let [head (first loc)
            src (pr-str top)
            env (:env (first (filter #(= loc (:form %)) (scoped-forms top))))
            bound (get env head)
            bound-n (when bound 1)
            loc-n (if bound 2 1)
            numbered (concat
                       (when bound [{:form bound :n bound-n}])
                       [{:form loc :n loc-n}])
            prose (concat
                    (when bound
                      [(str "[" bound-n "] " (pr-str bound) " is bound to " head
                            ", which has type " callee ".")])
                    [(str "[" loc-n "] " (pr-str loc) " calls " head ", which has type "
                          callee ", but only functions can be called.")])]
        (concat [(str "  " src)]
                (mark-lines src numbered)
                [""]
                (map #(str "  " %) prose))))))

(defn format-type-error
  "Explains a type error raised while checking the top-level form `top`.
   `ex` is the ExceptionInfo the checker threw."
  [top ex]
  (u/check-interrupt!)
  (let [data (ex-data ex)
        loc (::u/loc data)
        report (or (application-report top loc data)
                   (invoke-report top loc data)
                   (mismatch-report top loc data))
        lines (cond-> [(headline ex data)]
                report (into (cons "" report))
                (and loc (not report))
                (into (when-let [[src caret] (caret-lines top loc)]
                        ["" (str "  " src) (str "  " caret)]))
                :always (into (let [ds (vec (details data))]
                                (when (seq ds) (into [""] ds))))
                :always (into (flow-lines data)))]
    (str/join "\n" lines)))
