(ns lti-model.util
  (:require [clojure.string :as str]))

(def type-error-kw ::type-error)

; Keys in the ex-data of a type error, used by lti-model.errors to explain it.
; ::loc is the innermost form being checked when the error was raised.
; ::actual and ::expected are unparsed types, ::function and ::arguments
; (a vector of [form type]) are for failed applications.

(defn type-error? [e]
  (boolean (and #?(:clj (instance? clojure.lang.ExceptionInfo e) :scittle (some? (ex-data e)))
                (type-error-kw (ex-data e)))))

(defn make-exception
  "A new exception with message msg (a Java Exception on the JVM, a js/Error in Scittle)."
  [msg]
  #?(:clj (Exception. ^String msg)
     :scittle (js/Error. msg)))

(defn- throw-interrupted! []
  (throw #?(:clj (InterruptedException. "Type checking interrupted")
            :scittle (js/Error. "Type checking interrupted"))))

(defn check-interrupt!
  "Throws if the work should stop: when the interrupt flag in opts (the
   :lti-model/interrupt volatile!) is true, or on the JVM when the current thread has
   been interrupted (e.g. from the REPL with `Thread/interrupt`). Does not clear the
   flag or the thread's interrupt status. Scittle runs in one thread, so there only
   the flag applies."
  ([] (check-interrupt! nil))
  ([opts]
   #?(:clj (when (.isInterrupted (Thread/currentThread))
             (throw-interrupted!)))
   (when-let [flag (:lti-model/interrupt opts)]
     (when @flag (throw-interrupted!)))))

(defmacro handle-type-error [f & body]
  `(try (do ~@body)
        (catch #?(:clj clojure.lang.ExceptionInfo :scittle :default) e# 
          (if (type-error-kw (ex-data e#))
            (~f e#)
            (throw e#)))))

(defmacro throws-type-error? [e]
  `(handle-type-error (fn [e#]
                        ;(println (.getMessage e#))
                        true)
     (do ~e
         false)))

(defn Type? [t] (and (map? t) (keyword? (:op t))))

#_
(t/defalias Result
  '{:e E
    :t T})

(defn Result? [r]
  (and (map? r)
       (contains? r :e)
       (Type? (:t r))))

(defn ->Result [e t]
  {:post [(Result? %)]}
  {:e e
   :t t})

(defn ret-t [r]
  {:pre [(Result? r)]
   :post [(Type? %)]}
  (:t r))

(defn ret-e [r]
  {:pre [(Result? r)]}
  (:e r))

(def -Int {:op :Base :name 'Int})
(def -Str {:op :Base :name 'Str})
(def -Num {:op :Base :name 'Num})
(def -any {:op :Intersection :types #{}})
(def -nothing {:op :Union :types #{}})
(def -anyfunction {:op :IFn :methods []})

(defmacro ^:private make-op-predicate [nme]
  `(defn ~(symbol (str nme "?")) [t#]
     (= ~(keyword nme)
        (:op t#))))
(make-op-predicate IFn)
(make-op-predicate Base)
(make-op-predicate Poly)
(make-op-predicate Fn)
(make-op-predicate Seq)
(make-op-predicate Intersection)
(make-op-predicate Union)
(make-op-predicate Mu)
(make-op-predicate F)
(make-op-predicate PApp)
(make-op-predicate Scope)
(make-op-predicate EnclosingFnCase)
(make-op-predicate EnclosingFnType)
(make-op-predicate TypeCase)

(defn make-Fn [dom rng]
  {:pre [(vector? dom)
         (every? Type? dom)
         (Type? rng)]
   :post [(Type? %)]}
  {:op :Fn
   :dom dom
   :rng rng})

(defn make-IFn [& methods]
  {:pre [(every? Fn? methods)]
   :post [(Type? %)]}
  (let [methods (distinct methods)
        dom-counts (group-by (comp count :dom) methods)
        ; remove [Nothing ... -> t] methods if there are already
        ; arities that handle them at other types
        methods (if (< 1 (count methods))
                  (keep (fn [m]
                          (when (and (not (every? #{-nothing} (:dom m)))
                                     (< 1 (count (dom-counts (count (:dom m))))))
                            m))
                        methods)
                  methods)]
    {:op :IFn
     :methods (vec methods)}))

; Poly -> (Vec F)
(defn Poly-frees [p]
  {:pre [(Poly? p)]
   :post [(vector? %)
          (< 0 (count %))
          (every? F? %)]}
  (mapv (fn [s]
          {:pre [(symbol? s)]}
          {:op :F :name (with-meta (gensym s) {:original-name s})
           :original-name s})
        (:syms p)))

; Mu -> F
(defn Mu-free [p]
  {:pre [(Mu? p)]
   :post [(F? %)]}
  (let [s (:sym p)]
    (assert (symbol? s))
    {:op :F :name (with-meta (gensym s) {:original-name s})
     :original-name s}))

; (Seqable T) -> T
(defn make-U [ts]
  {:pre [(every? Type? ts)]
   :post [(Type? %)]}
  (let [ts (set
             (mapcat (fn [t]
                       (if (Union? t)
                         (:types t)
                         [t]))
                     ts))
        _ (assert (not (ts -nothing)))
        ts (if (contains? ts -Num)
             (disj ts -Int)
             ts)]
    (cond
      (contains? ts -any) -any
      (= (count ts) 1) (first ts)
      :else {:op :Union
             :types ts})))

; (Seqable T) -> T
(defn make-I [ts]
  {:pre [(every? Type? ts)]
   :post [(Type? %)]}
  (let [ts (mapcat (fn [t]
                     (if (Intersection? t)
                       (:types t)
                       [t]))
                   ts)
        ; (I Any t) => t
        ts (disj (set ts)
                 -any)
        ; (I (IFn) (IFn <arities>)) => (IFn <arities>)
        ts (if (and (contains? ts -anyfunction)
                    (some (fn [t]
                            (and (IFn? t)
                                 (seq (:methods t))))
                          ts))
             (disj ts -anyfunction)
             ts)]
    (cond
      ; (I Nothing t) => Nothing
      (contains? ts -nothing) -nothing
      ; (I t) => t
      (= (count ts) 1) (first ts)
      :else {:op :Intersection
             :types ts})))

; Name T [[Integer T -> T] Integer T -> (U nil T)] -> Scope
(defn abstract-by [n t f]
  (letfn [; Integer T -> T
          (name-to [outer t]
            {:pre [(:op t)
                   (integer? outer)]}
            (let [nt #(name-to outer %)
                  ntv #(mapv nt %)]
              (or (f name-to outer t)
                  (case (:op t)
                    (:B :Base) t
                    :Union (make-U (map nt (:types t)))
                    :Intersection (make-I (map nt (:types t)))
                    :Seq (update t :type nt)
                    :F (if (= n (:name t))
                         {:op :B
                          :index outer}
                         t)
                    :Mu (-> t
                            (update :type nt))
                    :Poly (-> t
                              (update :type nt)
                              (update :constraints (fn [cs]
                                                     (mapv #(-> %
                                                                (update :lower nt)
                                                                (update :upper nt))
                                                           cs)))
                              (update :bounds (fn [bs]
                                                (mapv #(-> %
                                                           (update :lower nt)
                                                           (update :upper nt))
                                                      bs))))
                    :Fn (-> t
                            (update :dom ntv)
                            (update :rng nt))
                    :IFn (update t :methods ntv)
                    :Scope (update t :scope #(name-to (inc outer) %))))))]
    {:op :Scope
     :scope (name-to 0 t)}))

; (Vec Name) T [Name T -> Scope] -> Scope
(defn abstract-all-by [syms t ab]
  {:pre [(vector? syms)]}
  (reduce (fn [t sym]
            (ab sym t))
          t
          (rseq syms)))

; [T -> T] T [T -> (U nil T)] -> T
(defn walk-type-by [f t custom-walk]
  (let [wlk #(f %)
        wlkv #(do
                (assert (vector? %))
                (mapv f %))]
    (or (custom-walk t)
        (case (:op t)
          (:F :Base :B) t
          :Union (make-U (map wlk (:types t)))
          :Intersection (make-I (map wlk (:types t)))
          :Seq (update t :type wlk)
          :Poly (-> t
                    (update :type wlk)
                    (update :constraints (fn [cs]
                                           (mapv #(-> %
                                                      (update :lower wlk)
                                                      (update :upper wlk))
                                                 cs)))
                    (update :bounds (fn [bs]
                                      (mapv #(-> %
                                                 (update :lower wlk)
                                                 (update :upper wlk))
                                            bs))))
          :Fn (-> t
                  (update :dom wlkv)
                  (update :rng wlk))
          :IFn (update t :methods wlkv)
          :PApp (-> t
                    (update :poly wlk)
                    (update :args wlkv))
          :Scope (update t :scope wlk)))))

; T Scope [[Int T -> T] Int T -> (U nil T)] -> T
(defn instantiate-by [image t f]
  {:pre [(Type? image)
         (= :Scope (:op t))]
   :post [(Type? %)]}
  (letfn [; Integer T -> T
          (replace [outer t]
            {:pre [(integer? outer)]
             :post [(:op %)]}
            (let [rp #(replace outer %)
                  rpv #(mapv rp %)]
              (or (f replace outer t)
                  (case (:op t)
                    (:F :Base) t
                    :Union (make-U (map rp (:types t)))
                    :Intersection (make-I (map rp (:types t)))
                    :Seq (update t :type rp)
                    :Mu (-> t
                            (update :type rp))
                    :Poly (-> t
                              (update :type rp)
                              (update :constraints (fn [cs]
                                                     (mapv #(-> %
                                                                (update :lower rp)
                                                                (update :upper rp))
                                                           cs)))
                              (update :bounds (fn [bs]
                                                (mapv #(-> %
                                                           (update :lower rp)
                                                           (update :upper rp))
                                                      bs))))
                    :B (if (= outer (:index t))
                         image
                         t)
                    :Fn (-> t
                            (update :dom rpv)
                            (update :rng rp))
                    :IFn (update t :methods rpv)
                    :Scope (update t :scope #(replace (inc outer) %))))))]
    (replace 0 (:scope t))))

; (Seqable T) Scope [T Scope -> T] -> T
(defn instantiate-all-by [images t ins]
  (reduce (fn [t image]
            (ins image t))
          t
          images))

; Poly (Seqable Type) [(Seqable T) Scope -> T] -> Type
(defn Poly-body-by [p images instantiate-all-fn]
  {:pre [(= :Poly (:op p))
         (= (count images) (count (:syms p)))]
   :post [(:op %)]}
  (instantiate-all-fn images (:type p)))

(defn Poly-constraints-by [p images instantiate-all]
  {:pre [(= :Poly (:op p))
         (= (count images) (count (:syms p)))]}
  (mapv (fn [c]
          (-> c
              (update :lower #(instantiate-all images %))
              (update :upper #(instantiate-all images %))))
        (:constraints p)))

(defn Poly-bounds-by [p images instantiate-all]
  {:pre [(= :Poly (:op p))
         (= (count images) (count (:bounds p)))]}
  (mapv (fn [b]
          (-> b
              (update :lower #(instantiate-all images %))
              (update :upper #(instantiate-all images %))))
        (:bounds p)))

; F Mu [T Scope -> T] -> Type
(defn Mu-body-by [image p instantiate-fn]
  {:pre [(Type? image)
         (Mu? p)]
   :post [(Type? %)]}
  (instantiate-fn image (:type p)))

(defn subst-by [sb t {:keys [abstract-all instantiate-all]}]
  {:pre [(map? sb)
         (Type? t)]
   :post [(Type? %)]}
  (->> t
       (abstract-all (vec (keys sb)))
       (instantiate-all (vec (vals sb)))))

; Mu -> Type
(defn unfold-by [m {:keys [Mu-body subst]}]
  {:pre [(Mu? m)]
   :post [(Type? %)]}
  (let [sym (Mu-free m)
        body (Mu-body sym m)]
    (subst {(:name sym) m} body)))

; (Seqable Sym) Type -> Poly
(defn Poly*-by [syms t abstract-all-fn & {:keys [constraints original-names bounds]}]
  {:pre [(every? symbol? syms)
         (apply distinct? syms)
         (vector? syms)
         (:op t)
         (or (nil? original-names)
             (and (= (count syms) (count original-names))
                  (every? symbol? original-names)
                  (apply distinct? original-names)))
         (or (nil? bounds)
             (= (count syms) (count bounds)))
         ]}
  (let [ab (abstract-all-fn syms t)
        constraints (mapv (fn [c]
                            (-> c
                                (select-keys [:lower :upper])
                                (update :lower #(abstract-all-fn syms %))
                                (update :upper #(abstract-all-fn syms %))))
                          constraints)
        bounds (mapv (fn [b]
                       (-> b
                           (update :lower #(abstract-all-fn syms %))
                           (update :upper #(abstract-all-fn syms %))))
                     (or bounds
                         (repeat (count syms) {:lower -nothing :upper -any})))]
    {:op :Poly
     :syms (or original-names (vec syms))
     :bounds bounds
     :constraints constraints
     :type ab}))

(defn validate-Mu-body [m]
  (case (:op m)
    :IFn nil
    (throw (ex-info (str "Not allowed in Rec body: " (:op m))
                    {type-error-kw true}))))

; Sym Type [Sym Scope -> Type] -> Type
(defn Mu*-by [sym t abstract-fn & {:keys [original-name]}]
  {:pre [(symbol? sym)
         (Type? t)
         ((some-fn nil? symbol?) original-name)]}
  (let [_ (validate-Mu-body t)
        ab (abstract-fn sym t)]
    {:op :Mu
     :sym (or original-name sym)
     :type ab}))

(defn make-TypeCase [t cases]
  {:pre [(Type? t)
         (vector? cases)
         (every? #(and (= 2 (count %))
                       (every? Type? %))
                 cases)]
   :post [(Type? %)]}
  {:op :TypeCase
   :t t
   :cases cases})

(defn make-EnclosingFnType [n]
  {:pre [(nat-int? n)]
   :post [(Type? %)]}
  {:op :EnclosingFnType
   :i n})

(defn resolve-EnclosingFnType [t opts]
  {:pre [(EnclosingFnType? t)]
   :post [(Type? %)]}
  (assert (< (:i t) (count (::enclosing-fn-stack opts))))
  ((::enclosing-fn-stack opts) (:i t)))

(defn parse-type-by [t {:keys [Poly* Mu* parse-type]} opts]
  (let [parse-fn-arity (fn [t opts]
                         {:pre [(vector? t)]}
                         (let [[args [_ ret & more]] (split-with (complement #{:->}) t)]
                           (when more
                             (throw (ex-info (str "Extra arguments after :-> in function type: " more)
                                             {type-error-kw true})))
                           {:op :Fn
                            :dom (mapv #(parse-type % opts) args)
                            :rng (parse-type ret opts)}))]
    (cond
      (vector? t) {:op :IFn
                   :methods [(parse-fn-arity t opts)]}
      ((every-pred seq? seq) t)
              (case (first t)
                 U (make-U (map #(parse-type % opts) (rest t)))
                 I (make-I (map #(parse-type % opts) (rest t)))
                 Seq {:op :Seq
                      :type (parse-type (second t) opts)}
                 All (let [[syms t] (rest t)]
                       (Poly* syms (parse-type t (update opts ::tvar (fnil into #{}) syms))))
                 Rec (let [[syms t] (rest t)]
                       (assert (= 1 (count syms)))
                       (Mu* (first syms) (parse-type t (update opts ::tvar (fnil into #{}) syms))))
                 TypeCase (let [[t & cases :as args] (rest t)
                                _ (assert (<= 1 (count args)))
                                _ (assert (even? (count cases)))]
                            (make-TypeCase (parse-type t opts)
                                           (vec (partition 2 (map #(parse-type % opts) cases)))))
                 EnclosingFn (let [[i :as args] (rest t)
                                   _ (assert (nat-int? i))
                                   _ (= 1 (count args))]
                               (resolve-EnclosingFnType
                                 (make-EnclosingFnType i) opts))
                 IFn (let [methods (mapv #(parse-fn-arity % opts) (rest t))]
                       ;(assert (seq methods)) ; (IFn) <=> AnyFunction
                       {:op :IFn
                        :methods methods}))
      ('#{Int} t) -Int
      ('#{Num} t) -Num
      ('#{Str} t) -Str
      ('#{Any} t) -any
      ('#{Nothing} t) -nothing
      ((every-pred symbol? #(contains? (::tvar opts) %)) t) {:op :F :name t}
      :else (assert false (str "Error parsing type: " t)))))

(defn unparse-type-by [t {:keys [Poly-frees
                                 Poly-body
                                 Poly-constraints
                                 Poly-bounds
                                 Mu-body
                                 unparse-type]} opts]
  (case (:op t)
    ; TODO move out the constraint/bounds logic
    :Poly (let [gs (Poly-frees t)
                body (unparse-type (Poly-body t gs) opts)
                constraints (mapv (fn [{:keys [lower upper]}]
                                    [(unparse-type lower opts) :< (unparse-type upper opts)])
                                  (Poly-constraints t gs))]
            (list 'All
                  (into (mapv (fn [v b]
                                (let [n ((some-fn #(when-not (::verbose-types opts)
                                                     (:original-name %))
                                                  :name) v)]
                                  (cond
                                    (and (= -any (:upper b))
                                         (= -nothing (:lower b)))
                                    n
                                    (= -any (:upper b))
                                    [n :lower (unparse-type (:lower b) opts)]
                                    (= -nothing (:lower b))
                                    [n :upper (unparse-type (:upper b) opts)]
                                    :else 
                                    [n :lower (unparse-type (:lower b) opts) :upper (unparse-type (:upper b) opts)])))
                              gs (Poly-bounds t gs))
                        (when (seq constraints)
                          [:constraints (set constraints)]))
                  body))
    :Mu (let [g (Mu-free t)
              body (unparse-type (Mu-body g t) opts)]
          (list 'Rec [(unparse-type g opts)] body))
    :F (or (when (not (::verbose-types opts))
             (:original-name t))
           (:name t))
    :B (:index t)
    :Union (if (empty? (:types t))
             'Nothing
             (list* 'U (mapv #(unparse-type % opts) (:types t))))
    :Intersection (if (empty? (:types t))
                    'Any
                    (list* 'I (mapv #(unparse-type % opts) (:types t))))
    :Seq (list 'Seq (unparse-type (:type t) opts))
    :Base (:name t)
    :Fn (let [dom (mapv #(unparse-type % opts) (:dom t))
              rng (unparse-type (:rng t) opts)]
          (vec (concat dom [:-> rng])))
    :IFn (let [methods (mapv #(unparse-type % opts) (:methods t))]
           (if (= 1 (count methods))
             (first methods)
             (doall (list* 'IFn methods))))
    :PApp (list* 'PApp (unparse-type (:poly t) opts)
                 (map #(unparse-type % opts) (:args t)))
    (assert nil (str "Cannot unparse type: " (pr-str t)))))

(defn variance? [v]
  (contains? #{:covariant :contravariant :invariant} v))

(defn merge-fv-variances [& vs]
  (letfn [(combine-variances [v1 v2]
            {:pre [(variance? v1)
                   (variance? v2)]
             :post [(variance? %)]}
            (if (= v1 v2)
              v1
              :invariant))]
    (apply merge-with combine-variances vs)))

(defn flip-variances [v]
  {:pre [(variance? v)]
   :post [(variance? %)]}
  ({:covariant :contravariant
    :contravariant :covariant
    :invariant :invariant}
   v))

(defn fv-variances-by [t {:keys [fv-variances]}]
  (let []
    (case (:op t)
      (:B :Base) {}
      :F {(with-meta (:name t) (select-keys t [:original-name]))
          :covariant}
      :Scope (fv-variances (:scope t))
      (:Intersection :Union) (apply merge-fv-variances (map fv-variances (:types t)))
      :Seq (fv-variances (:type t))
      :Fn (let [dom (apply merge-fv-variances
                           (map (fn [t]
                                  (let [vs (fv-variances t)]
                                    (zipmap (keys vs)
                                            (map flip-variances (vals vs)))))
                                (:dom t)))
                rng (fv-variances (:rng t))]
            (merge-fv-variances dom rng))
      :IFn (apply merge-fv-variances (map fv-variances (:methods t)))
      (assert nil (str "Cannot find fv for type: " (pr-str t))))))

(defn fv-by [t {:keys [fv-variances]}]
  (set (keys (fv-variances t))))

(defn constant-type-fn [parse-type]
  {'app (parse-type '(All [a b] [[a :-> b] a :-> b]))
   'appid (parse-type '(All [a] [[a :-> a] a :-> a]))
   'map (parse-type '(All [a b] [[a :-> b] (Seq a) :-> (Seq b)]))
   'app0 (parse-type '(All [a b] [[a :-> b] :-> [a :-> b]]))
   'app2 (parse-type '(All [a b c] [[a b :-> c] a b :-> c]))
   'id (parse-type '(All [a] [a :-> a]))
   '+ (parse-type '[Int Int :-> Int])
   '+' (parse-type '(IFn [Int Int :-> Int]
                         [Num Num :-> Num]))
   'inc (parse-type '[Int :-> Int])
   'inc' (parse-type '(IFn [Int :-> Int]
                           [Num :-> Num]))
   'comp (parse-type '(All [a b c] [[b :-> c] [a :-> b] :-> [a :-> c]]))
   'every-pred (parse-type '(All [a] [[a :-> Any] [a :-> Any] :-> [a :-> Any]]))
   'partial (parse-type '(All [a b c] [[a b :-> c] a :-> [b :-> c]]))
   'reduce (parse-type '(All [a c] [[a c :-> a] a (Seq c) :-> a]))
   'mapT (parse-type '(All [a b] [[a :-> b] :-> (All [r] [[r b :-> r] :-> [r a :-> r]])]))
   'intoT (parse-type '(All [a b] [(Seq b) (All [r] [[r b :-> r] :-> [r a :-> r]]) (Seq a) :-> (Seq b)]))
   })

(defn type-for-symbol-with [env e constant-type]
  {:post [(Type? %)]}
  (or (get env e)
      (constant-type e)
      (throw (make-exception (str "Bad symbol: " e)))))

(defn type-for-value [e]
  {:post [(Type? %)]}
  (cond
    (integer? e) -Int
    (string? e) -Str
    :else (throw (make-exception (str "Bad value: " e)))))

(defn expected-error-with [msg t P e unparse-type]
  (throw (ex-info
           (str msg "\nActual:\n\t" (print-str (unparse-type t)) "\nExpected:\n\t" (print-str (unparse-type P))
                "\nin:\n\t" e)
           {type-error-kw true
            ::actual (unparse-type t)
            ::expected (unparse-type P)})))

(defn indent-str-by [ind s]
  (apply str
         (interpose (str "\n" ind)
                    (str/split-lines s))))

(defn subtype-Seq?-with [s t subtype?]
  {:pre [(Seq? s)
         (Seq? t)]
   :post [(boolean? %)]}
  (subtype? (:type s) (:type t)))

(defn base-supers [t]
  {:pre [(Base? t)]
   :post [((some-fn nil? (every-pred set? seq)) %)
          (not (contains? % t))]}
  ({'Int #{-Num}}
   (:name t)))

(defn subtype-Base-left?-with [s t subtype?]
  {:pre [(Base? s)]
   :post [(boolean? %)]}
  (boolean
    (when-let [s (base-supers s)]
      (subtype? (make-U s) t))))

(defn subtype-Union-Intersection?-with [s t subtype?]
  {:pre [((some-fn Intersection? Union?) s t)]
   :post [(boolean? %)]}
  (cond
    (Intersection? t) (every? #(subtype? s %) (:types t))
    (Union? s)        (every? #(subtype? % t) (:types s))
    (Intersection? s) (boolean (some #(subtype? % t) (:types s)))
    (Union? t)        (boolean (some #(subtype? s %) (:types t)))
    :else (throw (make-exception "impossible"))))

(defn subtype-Fn?-with [s t subtype?]
  {:pre [(Fn? s)
         (Fn? t)]
   :post [(boolean? %)]}
  (and (= (count (:dom s))
          (count (:dom t)))
       (every? identity
               (map subtype?
                    (:dom t)
                    (:dom s)))
       (subtype? (:rng s)
                 (:rng t))))

(defn subtype-IFn?-with [s t subtype-Fn?]
  {:pre [((every-pred IFn?) s t)]
   :post [(boolean? %)]}
  (let [ms (:methods t)
        _ (assert (vector? ms))]
    (every? #(boolean
               (some (fn [s] (subtype-Fn? s %))
                     (:methods s)))
            ms)))

(defn with-source
  "The type t, remembering the source form e it was checked from. The source is
   metadata, so it does not change the type's equality."
  [t e]
  (vary-meta t assoc ::source e))

(defn sources-of
  "The source forms that the members of the type t were checked from, in order. A
   union's members and a sequence's element type carry their own sources."
  [t]
  (cond
    (contains? (meta t) ::source) [(::source (meta t))]
    (= :Union (:op t)) (vec (mapcat sources-of (:types t)))
    (= :Seq (:op t)) (sources-of (:type t))
    :else []))
