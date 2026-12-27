; Data flow diagrams for type errors in applications of polymorphic functions.
;
; The signature of the function has its atoms (type variables and base types)
; marked + (covariant) or - (contravariant) by their position. Each atom is a
; node in a flow graph, together with the atoms of the argument types and the
; expected type:
;
;   - an argument that is a plain type flows in to the signature atom it is
;     passed to, so the two are the same node;
;   - a function argument is paired with the function's parameter type by
;     shape: a + position flows out to the argument, a - position flows in
;     from it;
;   - the result flows out to the expected type;
;   - the occurrences of one type variable flow from their - positions to
;     their + positions.
;
; Nodes are numbered in the order their values are computed: a topological
; order of the graph, taking the earliest-positioned ready node first. The
; trace is of the shape of the types, not of the constraint solver's state.
;
; Input is the unparsed types lti-model.util produces.
(ns lti-model.flow
  (:require [clojure.string :as str]
            [lti-model.util :as u]))

(defn- flip [p] (if (= :+ p) :- :+))

(defn- fn-type? [t] (boolean (and (vector? t) (some #{:->} t))))

(defn- split-fn [t]
  (let [[dom [_ rng]] (split-with #(not= :-> %) t)]
    [(vec dom) rng]))

(defn- strip-poly [t]
  (if (and (seq? t) (= 'All (first t))) (nth t 2) t))

(defn- binders-of [t]
  (when (and (seq? t) (= 'All (first t)))
    (->> (second t)
         (map #(if (vector? %) (first %) %))
         (filter symbol?)
         (map str)
         set)))

(defn- constraint-fns
  "The function types of the constraints on the binders of an All type, in print order.
   A constraint [x :< F] with F a function type makes F a shape the variables must fit."
  [t]
  (when (and (seq? t) (= 'All (first t)))
    (let [v (vec (second t))
          i (.indexOf v :constraints)]
      (when (>= i 0)
        (sort-by pr-str (for [[_ op f] (nth v (inc i)) :when (and (= :< op) (fn-type? f))]
                          f))))))

(defn- join-parts [parts]
  (vec (apply concat (interpose [" "] parts))))

(defn- items
  "The printed pieces of t in print order: strings are literal text, and
   {:atom name :pol p :slot s} marks each atom. `slot` is :dom or :rng for the
   top-level part of a signature."
  [t pol slot]
  (cond
    (fn-type? t)
    (let [[dom rng] (split-fn t)
          parts (concat (for [d dom] (items d (flip pol) (or slot :dom)))
                        [[":->"]]
                        [(items rng pol (or slot :rng))])]
      (vec (concat ["["] (join-parts parts) ["]"])))

    (and (seq? t) (= 'All (first t)))
    (let [[_ binders body] t]
      (vec (concat [(str "(All " (pr-str binders) " ")]
                   (items body pol slot)
                   [")"])))

    (seq? t)
    (let [[head & args] t]
      (vec (concat ["(" (str head)]
                   (mapcat (fn [a] (concat [" "] (items a pol slot))) args)
                   [")"])))

    (symbol? t) [{:atom (str t) :pol pol :slot slot}]

    :else [(pr-str t)]))

(defn- atom-count [its] (count (filter map? its)))

(defn- number-atoms
  "Gives each atom in its the value start, start+1, ... under key k, in order."
  [its start k]
  (second
    (reduce (fn [[n out] it]
              (if (map? it)
                [(inc n) (conj out (assoc it k n))]
                [n (conj out it)]))
            [start []] its)))

(defn- number-parts
  "Gives the atoms of several pieces consecutive ids under key k.
   Returns [next-id parts]."
  [parts start k]
  (reduce (fn [[n out] p]
            [(+ n (atom-count p)) (conj out (number-atoms p n k))])
          [start []] parts))

(defn- render
  "Text of the pieces, and the start column of each atom in that text."
  [its atom-text]
  (reduce (fn [{:keys [text cols]} it]
            (if (string? it)
              {:text (str text it) :cols cols}
              {:text (str text (atom-text it)) :cols (conj cols (count text))}))
          {:text "" :cols []} its))

(defn- marks-line
  "A line with + or - under each column."
  [cols pols]
  (let [width (inc (apply max -1 cols))
        chars (reduce (fn [cs [c p]] (assoc cs c (if (= :+ p) \+ \-)))
                      (vec (repeat width \space))
                      (map vector cols pols))]
    (str/join chars)))

(defn- pad [s w]
  (str s (apply str (repeat (- w (count s)) " "))))

(defn- side-by-side
  "Lays blocks of lines out in columns, each block as wide as its widest line."
  [blocks gap]
  (let [widths (map (fn [b] (apply max 0 (map count b))) blocks)
        n (apply max 0 (map count blocks))]
    (for [r (range n)]
      (str/trimr (apply str (map (fn [b w]
                                   (str (pad (get b r "") w) (apply str (repeat gap \space))))
                                 blocks widths))))))

(defn- topo-order
  "Node ids in an order where every edge goes forward. Among the ready nodes the
   smallest id comes first. Nodes on a cycle are taken in id order."
  [nodes edges]
  (loop [order [] remaining (sort nodes)]
    (u/check-interrupt!)
    (if (empty? remaining)
      order
      (let [rem (set remaining)
            ready (remove (fn [n] (some (fn [{:keys [from to]}]
                                          (and (= to n) (rem from) (not= from n)))
                                        edges))
                          remaining)
            n (first (if (seq ready) ready remaining))]
        (recur (conj order n) (remove #(= n %) remaining))))))

(defn- bounds-line
  "`lower <: v <: upper` for a type variable v, from the flows into and out of it."
  [v lower-names upper-names]
  (str (if (seq lower-names) (str/join " | " lower-names) "Nothing")
       " <: " v " <: "
       (if (seq upper-names) (str/join " | " upper-names) "Any")))

(defn- shape
  "A line of text for the diagram: its items spelled out with their names, and for
   each atom the [start end) extent in the text and its flow number."
  [title its num]
  (reduce (fn [{:keys [text marks] :as acc} it]
            (if (string? it)
              (assoc acc :text (str text it))
              (let [start (count text)
                    end (+ start (count (:atom it)))]
                (assoc acc :text (str text (:atom it))
                           :marks (conj marks {:start start :end end :num (num it)
                                               :pol (:pol it)})))))
          {:title title :text "" :marks []}
          its))

(defn data-flow-diagram
  "The data flow of applying the polymorphic function type `fn-type` to argument
   types `arg-types`, which was expected to have type `expected` (nil if unknown).
   All types are unparsed. Returns a map with keys
     :signature  {:text :cols :pols}  the signature, with + / - marks
     :atoms      [{:role :name :pol :num}]  each atom with its flow number
     :columns    [{:title :text :cols :pols}]  the numbered instance, args, expected
     :flows      [{:from :from-name :to :to-name :label :dir}]  in flow order
     :unaligned  [string]  shapes that could not be paired
     :bounds     [{:var :lower :upper}]
   or nil if fn-type is not a polymorphic function taking as many arguments as given.
   Render with render-data-flow."
  [fn-type arg-types expected]
  (u/check-interrupt!)
  (when (and (seq? fn-type) (= 'All (first fn-type)))
    (let [body (strip-poly fn-type)]
      (when (fn-type? body)
        (let [[dom rng] (split-fn body)]
          (when (= (count dom) (count arg-types))
            (let [binders (binders-of fn-type)
                  dom-items (mapv #(items % :- :dom) dom)
                  rng-items (items rng :+ :rng)
                  ; the constraints' shapes are numbered with the signature, after it
                  con-items (mapv #(items % :- :dom) (constraint-fns fn-type))
                  [n1 all-sig] (number-parts (vec (concat (conj dom-items rng-items) con-items))
                                             0 :id)
                  sig-parts (vec (take (inc (count dom)) all-sig))
                  con-parts (vec (drop (inc (count dom)) all-sig))
                  [n2 arg-parts] (number-parts
                                   (mapv #(items (strip-poly %) :+ nil) arg-types) n1 :id)
                  [_ exp-parts] (number-parts
                                  (if expected [(items expected :+ nil)] []) n2 :id)
                  dom-n (vec (butlast sig-parts))
                  rng-n (vec (filter map? (last sig-parts)))
                  exp-atoms (when expected (filter map? (first exp-parts)))
                  dom-atoms (mapv #(filter map? %) dom-n)
                  arg-atoms (mapv #(filter map? %) arg-parts)
                  con-atoms (vec (filter map? (apply concat con-parts)))
                  sig-atoms (vec (concat (apply concat (conj dom-atoms rng-n)) con-atoms))
                  ; a plain argument passed to a plain input is the same node
                  aliased (into {}
                                (for [i (range (count dom))
                                      :let [d (dom-atoms i)
                                            a (arg-parts i)]
                                      :when (and (= 1 (count d)) (= :- (:pol (first d)))
                                                 (= 1 (count a)) (map? (first a)))]
                                  [(:id (first a)) (:id (first d))]))
                  canon (fn [id] (get aliased id id))
                  ; Flow records, for the diagram and the bounds.
                  pairings
                  (vec
                    (concat
                      (for [i (range (count dom))
                            :when (not (contains? (set (vals aliased))
                                                  (:id (first (dom-atoms i)))))
                            :when (= (count (dom-atoms i)) (count (arg-atoms i)))
                            [s o] (map vector (dom-atoms i) (arg-atoms i))]
                        (if (= :+ (:pol s))
                          {:from (:id s) :to (:id o) :label (str "arg " (inc i))
                           :from-name (:atom s) :to-name (:atom o)
                           :dir :out :kind :arg :arg (inc i)}
                          {:from (:id o) :to (:id s) :label (str "arg " (inc i))
                           :from-name (:atom o) :to-name (:atom s)
                           :dir :in :kind :arg :arg (inc i)}))
                      (when expected
                        (for [[s e] (map vector rng-n exp-atoms)]
                          {:from (:id s) :to (:id e) :label "result"
                           :from-name (:atom s) :to-name (:atom e)
                           :dir :out :kind :expected}))
                      (for [v binders
                            :let [ins (filter #(and (= v (:atom %)) (= :- (:pol %))) sig-atoms)
                                  outs (filter #(and (= v (:atom %)) (= :+ (:pol %))) sig-atoms)]
                            [i o] (for [i ins o outs] [i o])]
                        {:from (:id i) :to (:id o) :label v
                         :from-name v :to-name v :dir :tvar})
                      (for [i (range (count arg-types))
                            :let [poly-binders (binders-of (nth arg-types i))]
                            v poly-binders
                            :let [ins (filter #(and (= v (:atom %)) (= :- (:pol %))) (arg-atoms i))
                                  outs (filter #(and (= v (:atom %)) (= :+ (:pol %))) (arg-atoms i))]
                            [a b] (for [a ins b outs] [a b])]
                        {:from (:id a) :to (:id b) :label v
                         :from-name v :to-name v :dir :tvar})))
                  edges (vec (for [{:keys [from to] :as e} pairings
                                   :let [f (canon from) t (canon to)]
                                   :when (not= f t)]
                               (assoc e :from f :to t)))
                  all-ids (map :id (filter map? (concat (apply concat sig-parts)
                                                        (apply concat con-parts)
                                                        (apply concat arg-parts)
                                                        (apply concat exp-parts))))
                  nodes (distinct (map canon all-ids))
                  order (topo-order nodes edges)
                  num-of (zipmap order (map inc (range)))
                  num (fn [a] (num-of (canon (:id a))))
                  ; Bounds: what flows into each variable, and out of it to the expected type.
                  alias-lower (for [[arg-id sig-id] aliased
                                    :let [arg-atom (first (filter #(= arg-id (:id %))
                                                                  (apply concat arg-atoms)))
                                          sig-atom (first (filter #(= sig-id (:id %)) sig-atoms))]
                                    :when (and arg-atom sig-atom)]
                                [(:atom sig-atom) (:atom arg-atom)])
                  lower-of (fn [v]
                             (distinct
                               (concat
                                 (for [[sv an] alias-lower :when (= sv v)] an)
                                 (for [p pairings
                                       :when (and (= :in (:dir p)) (= v (:to-name p)))]
                                   (:from-name p)))))
                  upper-of (fn [v]
                             (distinct
                               (for [p pairings
                                     :when (and (= :expected (:kind p)) (= v (:from-name p)))]
                                 (:to-name p))))
                  sig-text (render (vec (concat ["["]
                                                (join-parts (concat (butlast sig-parts)
                                                                    [[":->"]]
                                                                    [(last sig-parts)]))
                                                ["]"]))
                                   #(str (num %)))
                  named (render (items fn-type :+ nil) :atom)
                  ; a node's name: the argument's type where it is one, else the signature's
                  name-of (into {} (for [a (concat (apply concat sig-parts)
                                                   (apply concat con-parts)
                                                   (apply concat exp-parts)
                                                   (apply concat arg-parts))
                                         :when (map? a)]
                                     [(canon (:id a)) (:atom a)]))
                  columns (vec (concat
                                 [{:title "instance"
                                   :text (:text sig-text)
                                   :cols (:cols sig-text)
                                   :pols (vec (map :pol (filter map? (apply concat sig-parts))))}]
                                 (map-indexed (fn [i p]
                                                {:title (str "arg " (inc i))
                                                 :text (:text (render p #(str (num %))))})
                                              arg-parts)
                                 (when expected
                                   [{:title "expected"
                                     :text (:text (render (first exp-parts) #(str (num %))))}])))
                  atoms (vec (concat
                               (for [a (concat (filter map? (apply concat sig-parts)) con-atoms)]
                                 {:role :signature :name (:atom a) :pol (:pol a) :num (num a)})
                               (for [[i ps] (map-indexed vector arg-parts)
                                     a (filter map? ps)]
                                 {:role :arg :arg (inc i) :name (:atom a) :pol (:pol a) :num (num a)})
                               (for [a (filter map? (apply concat exp-parts))]
                                 {:role :expected :name (:atom a) :pol (:pol a) :num (num a)})))
                  flows (vec (for [e (sort-by (juxt #(num-of (:from %)) #(num-of (:to %))) edges)]
                               {:from (num-of (:from e)) :from-name (name-of (:from e))
                                :to (num-of (:to e)) :to-name (name-of (:to e))
                                :label (:label e) :dir (:dir e)}))
                  unaligned (vec (when (some #(not= (count (dom-atoms %)) (count (arg-atoms %)))
                                             (range (count dom)))
                                   ["some argument shapes differ from their parameters: flow not traced"]))
                  bounds (vec (for [v binders]
                                {:var v :lower (vec (lower-of v)) :upper (vec (upper-of v))}))
                  shapes (vec (concat
                                [(assoc (shape "signature"
                                               (vec (concat ["["]
                                                            (join-parts (concat (butlast sig-parts)
                                                                                [[":->"]]
                                                                                [(last sig-parts)]))
                                                            ["]"]))
                                               num)
                                        :role :signature)]
                                (map-indexed (fn [i p] (shape (str "arg " (inc i)) p num))
                                             arg-parts)
                                (when expected
                                  [(shape "expected" (first exp-parts) num)])))]
              {:signature {:text (:text named)
                           :cols (:cols named)
                           :pols (vec (map :pol (filter map? (items fn-type :+ nil))))}
               :atoms atoms
               :columns columns
               :flows flows
               :unaligned unaligned
               :bounds bounds
               :shapes shapes})))))))

(defn flow-line
  "One line of the flows section: `from -> to label`, with the atoms' numbers and names."
  [{:keys [from from-name to to-name label]}]
  (format "%-14s -> %-14s %s"
          (str from " " from-name) (str to " " to-name) label))

(defn render-data-flow
  "The text of a data flow diagram from data-flow-diagram."
  [{:keys [signature columns flows unaligned bounds]}]
  (let [blocks (vec (for [{:keys [title text cols pols]} columns]
                      (cond-> [title text]
                        (seq cols) (conj (marks-line cols pols)))))]
    (str/join
      "\n"
      (concat
        [(str "signature: " (:text signature))
         (str "           " (marks-line (:cols signature) (:pols signature)))]
        (map #(str "  " %) (side-by-side blocks 4))
        ["" "flows:"]
        (map #(str "  " (flow-line %)) flows)
        (map #(str "  " %) unaligned)
        ["" "bounds:"]
        (for [{:keys [var lower upper]} bounds]
          (str "  " (bounds-line var lower upper)))))))
