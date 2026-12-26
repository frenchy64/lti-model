(ns lti-model.internal
  (:require [lti-model.util :as u]
            [clojure.pprint :as pp]
            [lti-model.internal-eval]))

; Expressions
; e ::=
;       c                    ; constant functions
;     | n                    ; integers
;     | sym                  ; locals
;     | (ann (fn [x *] e) t) ; annotated functions
;     | (fn [x *] e)         ; unannotated functions (see `unreachable-closure-test` for how to eliminate)
;     | (ann e t)            ; type ascription
;     | [e *]                ; sequences

;Types
; t ::=
;       (IFn [t * :-> t]+) ;ordered intersection function types
;     | [t * :-> t]        ;function type
;     | a                  ;type variables
;     | Int                ;integers
;     | Num                ;numbers
;     | (U t *)            ;unions
;     | (I t *)            ;intersections
;     | (Seq t)            ;sequences
;     | (PApp t t *)       ;instantiation of polymorphic types

; Opts
; As in lti-model.core, functions that need checker state take an `opts` map as
; their LAST argument. Keys are namespaced to their owner:
;   ::subtype-seen   Set [T T]. cycle detection for subtype?, threaded by value
;   ::in-check-form  true while inside check-form
;   ::u/enclosing-fn-stack  see util.clj

; Type Abbreviations
;  Any = (I)
;  Nothing = (U)

; Name T -> Scope
(defn abstract [n t]
  (u/abstract-by n t (fn [name-to outer t]
                       (case (:op t)
                         nil))))

; (Vec Name) T -> Scope
(defn abstract-all [syms t]
  (u/abstract-all-by syms t abstract))

; [T -> T] T -> T
(defn walk-type [f t]
  (u/walk-type-by f t
                  (fn [t]
                    (case (:op t)
                      nil))))

; T Scope -> T
(defn instantiate [image t]
  {:pre [(u/Scope? t)
         (u/Type? image)]
   :post [(u/Type? %)]}
  (u/instantiate-by image t
                    (fn [replace outer t]
                      (case (:op t)
                        nil))))

; (Seqable T) Scope -> T
(defn instantiate-all [images t]
  (u/instantiate-all-by images t instantiate))

; Poly (Seqable Type) -> Type
(defn Poly-body [p images]
  (u/Poly-body-by p images instantiate-all))
; Sym Mu -> Type
(defn Mu-body [sym p]
  (u/Mu-body-by sym p instantiate))

(defn Poly* [syms t & args]
  (apply u/Poly*-by syms t abstract-all args))
(defn Mu* [sym t & args]
  (apply u/Mu*-by sym t abstract args))

(declare unparse-type resolve-EnclosingFnCase)

; Any Opts -> T
(defn parse-type
  ([t] (parse-type t {}))
  ([t opts]
   (let [default-fn #(u/parse-type-by t {:Poly* Poly*
                                         :Mu* Mu*
                                         :parse-type parse-type}
                                      opts)
         special-case (and (seq? t)
                           (next t)
                           ('#{PApp TypeCase} (first t)))]
     (cond
       special-case
       (case special-case
         PApp
         (let [[psyn & targssyn :as args] (rest t)
               _ (assert (seq args))
               p (parse-type psyn opts)
               _ (assert (u/Poly? p) (unparse-type p opts))
               targs (mapv #(parse-type % opts) targssyn)]
           {:op :PApp
            :poly p
            :args targs})
         TypeCase
         (let [[t & cases :as args] (rest t)
               _ (assert (seq args))
               _ (assert (even? (count cases)))
               case-pairs (vec (partition 2 (map #(parse-type % opts) cases)))]
           {:op :TypeCase
            :t (parse-type t opts)
            :cases case-pairs}))
       :else (default-fn)))))

(defn Poly-constraints [p images]
  {:pre [(= :Poly (:op p))
         (= (count images) (count (:syms p)))]}
  (u/Poly-constraints-by p images instantiate-all))

(defn Poly-bounds [p images]
  {:pre [(u/Poly? p)
         (= (count images) (count (:bounds p)))]}
  (u/Poly-bounds-by p images instantiate-all))

; T Opts -> Any
(defn unparse-type
  ([t] (unparse-type t {}))
  ([t opts]
   (case (:op t)
     :TypeCase (list* 'TypeCase (unparse-type (:t t) opts)
                      (->> (:cases t)
                           (mapcat identity)
                           (map #(unparse-type % opts))))
     :EnclosingFnType (list 'EnclosingFn (:i t))
     (u/unparse-type-by t
                        {:Poly-frees u/Poly-frees
                         :Poly-body Poly-body
                         :Poly-constraints Poly-constraints
                         :Poly-bounds Poly-bounds
                         :Mu-body Mu-body
                         :unparse-type unparse-type}
                        opts))))

(declare fv-variances)

(defn Poly-bounds-fv-variances [bounds]
  (apply u/merge-fv-variances
         (map (fn [{:keys [lower upper]}]
                (u/merge-fv-variances (fv-variances lower)
                                      (fv-variances upper)))
              bounds)))

(defn Poly-bounds-fv [bounds]
  (set (keys (Poly-bounds-fv-variances bounds))))

(defn Poly-constraints-fv-variances [constraints]
  (apply u/merge-fv-variances
         (map (fn [{:keys [lower upper]}]
                (u/merge-fv-variances (fv-variances lower)
                                      (fv-variances upper)))
              constraints)))

(defn Poly-constraints-fv [constraints]
  (set (keys (Poly-constraints-fv-variances constraints))))

(defn fv-variances [t]
  (case (:op t)
    ; FIXME :constraints variances?
    :Poly (u/merge-fv-variances (fv-variances (:type t))
                                (Poly-bounds-fv-variances (:bounds t))
                                (Poly-constraints-fv-variances (:constraints t)))
    (u/fv-variances-by t {:fv-variances fv-variances})))

(defn fv [t]
  (u/fv-by t {:fv-variances fv-variances}))

(def constant-type (u/constant-type-fn parse-type))

(defn type-for-symbol [env e]
  (u/type-for-symbol-with env e constant-type))

(declare subtype?)

(defn subtype-Seq? [s t opts]
  {:pre [(u/Seq? s)
         (u/Seq? t)]
   :post [(boolean? %)]}
  (u/subtype-Seq?-with s t #(subtype? %1 %2 opts)))

(defn subtype-Base-left? [s t opts]
  {:pre [(u/Base? s)]
   :post [(boolean? %)]}
  (u/subtype-Base-left?-with s t #(subtype? %1 %2 opts)))

(defn subtype-Union-Intersection? [s t opts]
  {:pre [((some-fn u/Intersection? u/Union?) s t)]
   :post [(boolean? %)]}
  (u/subtype-Union-Intersection?-with s t #(subtype? %1 %2 opts)))

(defn subtype-Fn? [s t opts]
  {:pre [(u/Fn? s)
         (u/Fn? t)]
   :post [(boolean? %)]}
  (u/subtype-Fn?-with s t #(subtype? %1 %2 opts)))

(defn subtype-IFn? [s t opts]
  {:pre [((every-pred u/IFn?) s t)]
   :post [(boolean? %)]}
  (u/subtype-IFn?-with s t #(subtype-Fn? %1 %2 opts)))

(defn subst [sb t]
  {:pre [(map? sb)
         (u/Type? t)]
   :post [(u/Type? %)]}
  (u/subst-by sb t {:abstract-all abstract-all
                    :instantiate-all instantiate-all}))

(defn unfold [m]
  (u/unfold-by m {:Mu-body Mu-body
                  :subst subst}))

(defn apply-PApp [p]
  {:pre [(u/PApp? p)]
   :post [(u/Type? %)]}
  (let [poly (:poly p)
        args (:args p)
        _ (assert (u/Poly? poly))
        _ (assert (vector args))]
    (Poly-body poly args)))


(defn resolve-TypeCase [t opts]
  {:pre [(u/TypeCase? t)]
   :post [(u/Type? %)]}
  (let [subject (:t t)
        _ (assert (u/Type? subject)
                  t)
        cases (:cases t)
        _ (assert (vector? cases))]
    (u/make-I (keep (fn [[l r]]
                      ; eg. (TypeCase subject l r) => r
                      ;     if t <: l
                      (when (subtype? subject l opts)
                        r))
                    cases))))

;Note: EnclosingFn are resolved immediately in `parse-type`, and
;      so should not appear here
(def resolvable? (some-fn u/Mu? u/PApp? u/TypeCase?))

(defn resolve-type [t opts]
  {:pre [(u/Type? t)]
   :post [(u/Type? %)]}
  (case (:op t)
    :Mu (unfold t)
    :TypeCase (resolve-TypeCase t opts)
    :PApp (apply-PApp t)))

(defn fully-resolve-type [t opts]
  (loop [t t
         seen #{}]
    (let [_ (when (seen t)
              (throw (Exception. (str "Infinite type detected: "
                                      (unparse-type t opts)))))]
      (if (resolvable? t)
        (recur (resolve-type t opts) (conj seen t))
        t))))

(defn subtype? [s t opts]
  {:pre [(u/Type? s)
         (u/Type? t)
         (not ((some-fn u/EnclosingFnCase?) s t))]
   :post [(boolean? %)]}
  (let [seen (::subtype-seen opts #{})]
    (if (or (seen [s t])
            (= s t))
      true
      (let [opts (assoc opts ::subtype-seen (conj seen [s t]))]
        (cond
          ((some-fn u/Intersection? u/Union?) s t) (subtype-Union-Intersection? s t opts)

          (u/Mu? s) (subtype? (unfold s) t opts)
          (u/Mu? t) (subtype? s (unfold t) opts)

          (u/TypeCase? s) (subtype? (resolve-TypeCase s opts) t opts)
          (u/TypeCase? t) (subtype? s (resolve-TypeCase t opts) opts)

          (and (u/Poly? s)
               (u/PApp? t))
          (subtype? s (:poly t) opts)

          ((every-pred u/IFn?) s t) (subtype-IFn? s t opts)

          ((every-pred u/Seq?) s t) (subtype-Seq? s t opts)

          (u/Base? s) (subtype-Base-left? s t opts)

          :else false)))))

(defn expected-error [msg actual expected e opts]
  (u/expected-error-with msg actual expected e #(unparse-type % opts)))

(defn check-app [cop cargs opts]
  {:pre [(u/Type? cop)
         (every? u/Type? cargs)]
   :post [((some-fn nil? u/Type?) %)]}
  (let [cop (fully-resolve-type cop opts)]
    (case (:op cop)
      :Union (let [ts (:types cop)
                   _ (assert (some? ts))
                   rngs (mapv #(check-app % cargs opts) ts)]
               (when (every? u/Type? rngs)
                 (u/make-U rngs)))
      :Intersection (let [ts (:types cop)
                          _ (assert (some? ts))
                          rngs (vec
                                 (keep #(u/handle-type-error
                                          (fn [_] nil)
                                          (check-app % cargs opts))
                                       ts))]
                      (when (seq rngs)
                        (u/make-I rngs)))
      ; unordered intersections
      :IFn (let [as (keep (fn [m]
                            {:pre [(u/Fn? m)]
                             :post [((some-fn nil? u/Type?) %)]}
                            (when (= (count cargs)
                                     (count (:dom m)))
                              (when (every? identity (map #(subtype? %1 %2 opts) cargs (:dom m)))
                                (:rng m))))
                          (:methods cop))]
             (when (seq as)
               (u/make-I as)))
      :Poly (throw (ex-info (str "Cannot invoke polymorphic function, must instantiate: "
                                 (unparse-type cop opts))
                            {u/type-error-kw true})))))

(declare check)

(def reserved-symbols '#{ann fn fn*})

; Env Expr T Opts -> Result
(defn check-fn [env e exp opts]
  {:pre [(map? env)
         ((every-pred seq? seq) e)
         (u/Type? exp)]
   :post [(u/Result? %)]}
  (let [args (next e)
        [plist body & more] args
        _ (when more
            (throw (ex-info (str "Extra arguments to 'fn': " more)
                            {u/type-error-kw true})))
        _ (assert (= 2 (count args)) "Not enough arguments to 'fn'")
        _ (assert (and (vector? plist)
                       (every? symbol? plist))
                  (str "'fn' takes a vector of arguments, found " plist))
        _ (assert (not-any? reserved-symbols plist)
                  (str "Cannot use reserved symbol: "
                       (some reserved-symbols plist)))
        ; check body. no use for return type because entire interface is provided
        ; for each function, so it's thrown away.
        _ ((fn chk-fn [exp]
             (let [exp (fully-resolve-type exp opts)]
               (case (:op exp)
                 :Intersection (let [rs (mapv chk-fn (:types exp))]
                                 (when (every? identity rs)
                                   (u/make-I (map u/ret-t rs))))
                 :IFn (let [_ (mapv (fn [m]
                                      {:pre [(u/Fn? m)]}
                                      (let [dom (:dom m)
                                            _ (when-not (= (count plist) (count dom))
                                                (throw (ex-info (str "Function does not match expected number of parameters"
                                                                     "\nActual:\n\t" (count plist)
                                                                     "\nExpected:\n\t" (count dom)
                                                                     "\nExpected type:\n\t" (unparse-type m opts)
                                                                     "\nin:\n\t" e)
                                                                {u/type-error-kw true})))
                                            env (merge env (zipmap plist dom))
                                            rng (check env body
                                                       (update opts ::u/enclosing-fn-stack (fnil conj [])
                                                               {:op :IFn
                                                                :methods [m]}))
                                            rng-t (u/ret-t rng)
                                            exp (:rng m)
                                            _ (when-not (subtype? rng-t exp opts)
                                                (expected-error "Unexpected function body"
                                                                rng-t
                                                                exp
                                                                (pr-str body)
                                                                opts))]
                                        nil))
                                    (:methods exp))]
                        nil))))
           exp)]
    (u/->Result (list 'ann e (unparse-type exp opts))
                exp)))

; Env Expr Opts -> Result
(defn check [env e opts]
  {:pre [(map? env)]
   :post [(u/Result? %)]}
  (cond
    ; locals shadow globals, except when used as a special form like (ann ...)
    (symbol? e) (u/->Result e (type-for-symbol env e))
    ((some-fn integer? string?) e) (u/->Result e (u/type-for-value e))
    (vector? e) (let [rs (mapv #(check env % opts) e)]
                  (u/->Result (mapv u/ret-e rs)
                              {:op :Seq
                               :type (u/make-U (map u/ret-t rs))}))
    ((every-pred seq? seq) e)
             (let [[op & args] e]
               (case op
                 fn (throw (Exception. (str "Function requires annotation: " e)))
                 ann (let [[e' at & more] args
                           _ (when more
                               (throw (ex-info (str "Extra arguments to 'ann': " more)
                                               {u/type-error-kw true})))
                           _ (assert (= 2 (count args)) "Not enough arguments to 'ann'")
                           exp (parse-type at opts)]
                       (cond
                         ; (ann (fn ...) t)
                         (and ((every-pred seq? seq) e')
                              ('#{fn fn*} (first e')))
                         (check-fn env e' exp opts)

                         ; (ann e t)
                         :else (let [r (check env e' opts)
                                     _ (when-not (subtype? (u/ret-t r) exp opts)
                                         (expected-error "Incorrect annotation for 'ann'"
                                                         (u/ret-t r)
                                                         exp
                                                         e
                                                         opts))]
                                 (u/->Result (list 'ann (u/ret-e r) (unparse-type exp opts))
                                             exp))))
                 (let [rcop (check env op opts)
                       cop (u/ret-t rcop)
                       rcargs (mapv #(check env % opts) args)
                       cargs (mapv u/ret-t rcargs)]
                   (if-let [t (check-app cop cargs opts)]
                     (u/->Result (map u/ret-e (cons rcop rcargs))
                                 t)
                     (throw (ex-info (str "Could not apply function: "
                                          "\nFunction:\n\t"
                                          (u/indent-str-by "\t" (with-out-str (pp/pprint (unparse-type cop opts))))
                                          "\nArguments:\n" (apply str (map #(println-str (str "\t" %)) (map #(unparse-type % opts) cargs)))
                                          "\n\nin:\n\t" e)
                                     {u/type-error-kw true}))))))
    :else (assert nil (str "Bad expression in check: " (pr-str e)))))

; Env Expr Opts -> Result
(defn check-form
  ([env e] (check-form env e {}))
  ([env e opts]
   (assert (not (::in-check-form opts)))
   (check env e (assoc opts
                       ::u/enclosing-fn-stack []
                       ::in-check-form true))))

;assumes form is well-typed
(defn eval-form [form]
  (binding [*ns* (the-ns 'lti-model.internal-eval)]
    (eval form)))
