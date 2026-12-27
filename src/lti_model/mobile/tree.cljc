(ns lti-model.mobile.tree
  "The document of the mobile structure editor: a form as a tree, edited with a small
   set of operations. A tree is always well formed, so there are no parentheses to
   balance. An empty slot is a hole, ::hole, which must be filled before the form runs.

   Nodes are ordinary forms: calls are lists, vectors are vectors, and atoms (symbols,
   integers, strings, keywords) are themselves. A selection is a path: a vector of child
   indices from the root, [] for the root.

   Every operation takes a state {:tree t :sel path :undo [...] :redo [...]} and returns
   the new state, or the same state when the operation does not apply. Undo and redo
   keep the trees and selections. Nothing here is specific to the browser."
  (:require [clojure.string :as str]))

(def hole ::hole)

(defn- seq-node? [x] (seq? x))
(defn- vec-node? [x] (vector? x))
(defn- parent-node? [x] (or (seq-node? x) (vec-node? x)))

(defn anon?
   "True for an anonymous function, #(...), written as (fn* [%...] (f ...)): its parameters
   are % symbols only (%, %1, %2, ...) and its body is one call. Its children are the
   elements of that call, so #(inc %) has the children inc and %, shown inside #( ). The
   parameter vector is not a child, so it cannot be selected apart from the function."
  [x]
  (and (seq-node? x) (= 3 (count x)) (= 'fn* (first x)) (vector? (second x))
       (every? #(and (symbol? %) (re-matches #"%\d*" (name %))) (second x))
       (seq-node? (nth x 2))))

(defn children
  "The child nodes of x, as a vector. Atoms have none."
  [x]
  (cond (anon? x) (vec (nth x 2))
        (parent-node? x) (vec x)
        :else []))

(defn rebuild
  "x with its children replaced by kids. Lists stay lists and vectors stay vectors. An
   anonymous function keeps its parameters."
  [x kids]
  (cond (anon? x) (list 'fn* (second x) (apply list kids))
        (seq-node? x) (apply list kids)
        (vec-node? x) (vec kids)
        :else x))

(defn node-at
  "The node at path, or nil when the path does not exist."
  [tree path]
  (reduce (fn [n i]
            (let [kids (children n)]
              (when (< -1 i (count kids)) (kids i))))
          tree path))

(defn valid-path?
  [tree path]
  (loop [n tree, [i & more :as p] (seq path)]
    (cond (empty? p) true
          (and (< -1 i (count (children n)))) (recur ((children n) i) more)
          :else false)))

(defn replace-at
  "The tree with the node at path replaced by new. Path [] replaces the root."
  [tree path new]
  (if (empty? path)
    new
    (let [[i & more] path
          kids (children tree)]
      (rebuild tree (assoc kids i (replace-at (kids i) more new))))))

(defn- splice-at
  "The tree with the child at path replaced by the nodes in items (which may be empty)."
  [tree path items]
  (let [parent (butlast path)
        i (last path)
        p (node-at tree parent)
        kids (children p)]
    (replace-at tree parent (rebuild p (vec (concat (subvec kids 0 i) items (subvec kids (inc i))))))))

(defn complete?
  "True when the tree has no holes."
  [tree]
  (cond (= hole tree) false
        (parent-node? tree) (every? complete? (children tree))
        :else true))

(defn holes
  "The paths of all holes, in reading order."
  ([tree] (holes tree []))
  ([tree path]
   (if (= hole tree)
     [path]
     (vec (mapcat (fn [i] (holes ((children tree) i) (conj path i)))
                  (range (count (children tree))))))))

(defn all-paths
  "The paths of every node, in reading order (parents before children)."
  ([tree] (all-paths tree []))
  ([tree path]
   (into [path]
         (mapcat (fn [i] (all-paths ((children tree) i) (conj path i)))
                 (range (count (children tree)))))))

;; Ops. Each is (op state) -> state.

(defn- state-with [s tree sel]
  (-> s
      (update :undo conj (select-keys s [:tree :sel]))
      (assoc :redo [] :tree tree :sel sel)))

(defn- edit
  "Applies a tree change that leaves the selection at sel (or the same path when sel is nil)."
  [s new-tree sel]
  (if (= new-tree (:tree s))
    s
    (state-with s new-tree (or sel (:sel s)))))

(defn new-state
  "A fresh state for tree, with the root selected."
  [tree]
  {:tree tree :sel [] :undo [] :redo []})

(defn selected [s] (node-at (:tree s) (:sel s)))

(defn- parent-path [path] (vec (butlast path)))

(defn- sibling-count [tree path]
  (count (children (node-at tree (parent-path path)))))

(defn- move-sel [s f]
  (let [p (:sel s)
        np (f p)]
    (if (and np (valid-path? (:tree s) np))
      (assoc s :sel np)
      s)))

(defn up [s] (move-sel s (fn [p] (when (seq p) (parent-path p)))))
(defn down [s] (move-sel s (fn [p] (when (valid-path? (:tree s) (conj p 0)) (conj p 0)))))

(defn- step [s d]
  (let [p (:sel s)]
    (if (empty? p)
      s
      (let [i (+ (peek p) d)]
        (move-sel s (fn [_] (when (< -1 i (sibling-count (:tree s) p)) (conj (parent-path p) i))))))))

(defn left [s] (step s -1))
(defn right [s] (step s 1))

(defn- path-before?
  "True when path a comes before b in reading order. A parent comes before its children;
   vector comparison would not do, as it compares lengths first."
  [a b]
  (loop [a (seq a), b (seq b)]
    (cond (and (nil? a) (nil? b)) false
          (nil? a) true
          (nil? b) false
          (< (first a) (first b)) true
          (> (first a) (first b)) false
          :else (recur (next a) (next b)))))

(defn next-hole
  "Selects the next hole after the selection in reading order, wrapping round. The
   selection is unchanged when the tree has no holes."
  [s]
  (let [hs (holes (:tree s))]
    (if (empty? hs)
      s
      (assoc s :sel (or (first (filter #(path-before? (:sel s) %) hs))
                        (first hs))))))

(defn select
  "Selects path, when it exists."
  [s path]
  (if (valid-path? (:tree s) path) (assoc s :sel (vec path)) s))

(defn fill
  "Replaces the selected node with node (a form, e.g. a symbol, an integer or a template
   such as (fn [x] ::hole))."
  [s node]
  (let [t (replace-at (:tree s) (:sel s) node)]
    (edit s t nil)))

(defn set-tree
  "Replaces the whole tree, selecting the root. Undoable."
  [s tree]
  (edit s tree []))

(defn delete
  "Replaces the selected node with a hole."
  [s]
  (fill s hole))

(defn wrap
  "Wraps the selected node in a call, (::hole node), and selects the new hole."
  [s]
  (let [p (:sel s)]
    (edit s (replace-at (:tree s) p (list hole (selected s))) (conj p 0))))

(defn unwrap
  "Replaces the selected call or vector with its contents, spliced into its parent. The
   first item is selected. Only applies below the root."
  [s]
  (let [p (:sel s)
        n (selected s)]
    (if (and (seq p) (parent-node? n) (seq (children n)))
      (edit s (splice-at (:tree s) p (children n)) p)
      s)))

(defn raise
  "Replaces the parent of the selected node with the selected node."
  [s]
  (let [p (:sel s)]
    (if (seq p)
      (edit s (replace-at (:tree s) (parent-path p) (selected s)) (parent-path p))
      s)))

(defn- sibling-right? [tree p]
  (and (seq p) (< (inc (peek p)) (sibling-count tree p))))

(defn slurp
  "Moves the next sibling of the selected node into the end of the selected node, when it
   is a call or vector."
  [s]
  (let [p (:sel s)
        n (selected s)]
    (if (and (parent-node? n) (sibling-right? (:tree s) p))
      (let [nxt-path (conj (parent-path p) (inc (peek p)))
            nxt (node-at (:tree s) nxt-path)
            t (-> (:tree s)
                  (splice-at nxt-path [])
                  (replace-at p (rebuild n (conj (vec (children n)) nxt))))]
        (edit s t nil))
      s)))

(defn barf
  "Moves the last child of the selected call or vector out, to just after it. The child
   becomes a sibling of the selected node."
  [s]
  (let [p (:sel s)
        n (selected s)
        kids (children n)]
    (if (and (seq p) (parent-node? n) (seq kids))
      (let [parent (parent-path p)
            i (peek p)
            t1 (replace-at (:tree s) p (rebuild n (pop kids)))
            pn (node-at t1 parent)
            pkids (children pn)
            t (replace-at t1 parent (rebuild pn (vec (concat (subvec pkids 0 (inc i))
                                                             [(peek kids)]
                                                             (subvec pkids (inc i))))))]
        (edit s t nil))
      s)))

(defn duplicate
  "Copies the selected node to just after it, and selects the copy."
  [s]
  (let [p (:sel s)]
    (if (seq p)
      (let [parent (parent-path p)
            pn (node-at (:tree s) parent)
            kids (children pn)
            i (peek p)
            t (replace-at (:tree s) parent
                          (rebuild pn (vec (concat (subvec kids 0 (inc i))
                                                   [(selected s)]
                                                   (subvec kids (inc i))))))]
        (edit s t (conj parent (inc i))))
      s)))

(defn move
  "Swaps the selected node with its left (-1) or right (1) sibling. The selection follows.
   The head of a call (its first item) stays first, so it cannot be moved or passed."
  [s d]
  (let [p (:sel s)]
    (if (seq p)
      (let [parent (parent-path p)
            pn (node-at (:tree s) parent)
            kids (children pn)
            lo (if (seq-node? pn) 1 0)
            j (+ (peek p) d)]
        (if (and (< (dec lo) j (count kids)) (>= j lo) (< (peek p) (count kids)) (>= (peek p) lo))
          (let [kids' (-> kids (assoc (peek p) (kids j)) (assoc j (kids (peek p))))]
            (edit s (replace-at (:tree s) parent (rebuild pn kids')) (conj parent j)))
          s))
      s)))

(defn append-hole
  "Adds a hole as the last child of the selected call or vector. The selection stays on
   the call, so pressing it again adds another hole."
  [s]
  (let [n (selected s)]
    (if (parent-node? n)
      (edit s (replace-at (:tree s) (:sel s) (rebuild n (conj (vec (children n)) hole))) nil)
      s)))

(defn undo [s]
  (if-let [prev (peek (:undo s))]
    (-> s
        (update :redo conj (select-keys s [:tree :sel]))
        (update :undo pop)
        (merge prev))
    s))

(defn redo [s]
  (if-let [nxt (peek (:redo s))]
    (-> s
        (update :undo conj (select-keys s [:tree :sel]))
        (update :redo pop)
        (merge nxt))
    s))

;; Palette support.

(defn- binders-of
  "The names bound by node, when it is a fn or let whose body the path is inside."
  [node]
  (when (and (seq-node? node) (seq node) (vector? (second node)))
    (case (first node)
      (fn fn*) (filter symbol? (second node))
      let (keep-indexed (fn [i x] (when (and (even? i) (symbol? x)) x)) (second node))
      nil)))

(defn locals-in-scope
  "The names bound by the fn and let forms that enclose the selected node, innermost
   last. Only binders of the enclosing forms count; the selected node's own names do not."
  [tree path]
  (vec (mapcat (fn [k]
                 (let [anc (node-at tree (vec (take k path)))]
                   (binders-of anc)))
               (range (count path)))))

;; Text in and out.

(defn- expanded-index
  "The position k of a parameter the reader gives a #(...), such as p2__17# or %2#, or nil.
   Readers differ in the gensym they use, so both forms are accepted."
  [x]
  (when (symbol? x)
    (let [n (name x)]
      (or (second (re-matches #"p(\d+)__\d+#?" n))
          (second (re-matches #"%(\d+)#" n))))))

(defn- expanded-anon?
  "True for (fn* [p1__3#] ...), what the reader makes of #(...)."
  [form]
  (and (seq-node? form) (= 'fn* (first form)) (vector? (second form))
       (every? expanded-index (second form))))

(defn- unexpand-anon
  "The #(...) that the reader expanded to (fn* [p1__3#] body): its parameters are named
   % when there is one, else %1, %2, ... by position, so the form reads back as #(...)."
  [[_ params & body]]
  (let [n (count params)
        rename (fn rn [x]
                 (if-let [k (expanded-index x)]
                   (if (= 1 n) '% (symbol (str "%" k)))
                   (cond (seq-node? x) (apply list (map rn x))
                         (vector? x) (mapv rn x)
                         :else x)))]
    (apply list 'fn* (mapv rename params) (map rename body))))

(defn from-form
  "A tree from a form read from text. The symbol ? reads as a hole, so the text of a
   partly written form (like (inc ?)) can be pasted in. A #(...) keeps its % parameters:
   the reader's expansion of it is read back as #(...)."
  [form]
  (cond (= '? form) hole
        (anon? form) (list 'fn* (second form) (from-form (nth form 2)))
        (expanded-anon? form) (from-form (unexpand-anon form))
        (seq-node? form) (rebuild form (mapv from-form form))
        (vec-node? form) (mapv from-form form)
        :else form))

(defn to-text
  "The text of the tree, with each hole written as ?. Meant for display and copying."
  [tree]
  (cond (= hole tree) "?"
        (anon? tree) (str "#(" (str/join " " (map to-text (children tree))) ")")
        (parent-node? tree)
        (let [inner (str/join " " (map to-text (children tree)))]
          (if (seq-node? tree) (str "(" inner ")") (str "[" inner "]")))
        :else (pr-str tree)))
