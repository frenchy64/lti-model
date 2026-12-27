(ns lti-mobile
  "The phone front end of lti-model's REPL. Instead of a text box, the form is a tree that
   is edited by tapping. A node is selected by tapping it; the toolbar's few operations
   act on the selection (wrap, splice, raise, slurp, barf, duplicate, delete, move); the
   palette fills the selected node. Holes (?) mark the slots still to fill. The tree
   model is src/lti_model/mobile/tree.cljc; the language and checker are the same .cljc
   files the other front ends use."
  (:require [clojure.string :as str]
            [lti-model.core :as lti]
            [lti-model.mobile.tree :as t]
            [lti-model.repl.run :as run]))

(def state
  "The tree editor's state (see lti-model.mobile.tree)."
  (atom (t/new-state (t/from-form '(inc ?)))))

(def log-entries
  "The most recent runs: {:src text :out printed-output}."
  (atom []))

(def message
  "A message for the status line, such as a read error, or nil."
  (atom nil))

(def show-text?
  "Whether the text view of the form is shown."
  (atom false))

(defn- esc [s]
  (-> (str s)
      (str/replace "&" "&amp;")
      (str/replace "<" "&lt;")
      (str/replace ">" "&gt;")
      (str/replace "\"" "&quot;")))

(defn- path->attr [p] (str/join "." p))

(defn- attr->path [s]
  (if (str/blank? s) [] (mapv #(js/parseInt % 10) (str/split s "."))))

(defn- node-html
  "The HTML for node n at path, with the selected path marked."
  [n path sel]
  (let [selc (if (= path sel) " sel" "")
        attr (str " data-p=\"" (path->attr path) "\"")]
    (cond
      (= t/hole n) (str "<span class=\"n hole" selc "\"" attr ">?</span>")
      (or (seq? n) (vector? n))
      (let [[open close] (if (seq? n) ["(" ")"] ["[" "]"])
            kids (map-indexed (fn [i k] (node-html k (conj path i) sel)) (t/children n))]
        (str "<span class=\"n " (if (seq? n) "call" "vec") selc "\"" attr ">"
             open (str/join " " kids) close "</span>"))
      :else (str "<span class=\"n atom" selc "\"" attr ">" (esc (pr-str n)) "</span>"))))

(def ops
  "The toolbar's operations on the selection, by name. Each is (state -> state)."
  {"up" t/up, "down" t/down, "left" t/left, "right" t/right, "next" t/next-hole
   "wrap" t/wrap, "unwrap" t/unwrap, "raise" t/raise, "slurp" t/slurp, "barf" t/barf
   "dup" t/duplicate, "delete" t/delete, "add" t/append-hole
   "mleft" #(t/move % -1), "mright" #(t/move % 1)
   "undo" t/undo, "redo" t/redo})

(defn- type-items [sel tree]
  (let [parent (when (seq sel) (t/node-at tree (vec (butlast sel))))
        ann-type? (and (seq? parent) (= 'ann (first parent)) (= 2 (peek sel)))]
    (when ann-type?
      [{:label "Int" :node 'Int} {:label "Num" :node 'Num} {:label "Str" :node 'Str}
       {:label "Any" :node 'Any} {:label "(Seq ?)" :node (list 'Seq t/hole)}
       {:label "[? :-> ?]" :node [t/hole :-> t/hole]}
       {:label "(U ? ?)" :node (list 'U t/hole t/hole)}
       {:label "(I ? ?)" :node (list 'I t/hole t/hole)}])))

(defn- palette-groups
  "The palette's groups of items for state s: each is [heading items]."
  [s]
  (let [tree (:tree s), sel (:sel s)
        locals (distinct (t/locals-in-scope tree sel))]
    (remove (comp empty? second)
            [["In scope" (for [l locals] {:label (str l) :node l})]
             ["Forms" [{:label "( ? )" :node (list t/hole)}
                       {:label "[ ]" :node []}
                       {:label "fn" :node (list 'fn ['x] t/hole)}
                       {:label "let" :node (list 'let ['x t/hole] t/hole)}
                       {:label "ann" :node (list 'ann t/hole t/hole)}]]
             ["Numbers" (for [i (range 10)] {:label (str i) :node i})]
             ["Types" (type-items sel tree)]
             ["Functions and values"
              (for [[sym ty] (sort-by (comp str key) lti/constant-type)]
                {:label (str sym) :node sym
                 :sub (pr-str (lti/unparse-type ty lti/default-opts))})]])))

(defn- flat-items [s] (vec (mapcat second (palette-groups s))))

(defn- palette-html [s]
  (let [counter (atom -1)]
    (str/join
      (for [[heading items] (palette-groups s)]
        (str "<div class=\"group\"><div class=\"gh\">" (esc heading) "</div><div class=\"chips\">"
             (str/join
               (for [{:keys [label sub]} items]
                 (str "<button class=\"chip\" data-act=\"fill:" (swap! counter inc) "\">"
                      (esc label)
                      (when sub (str "<small>" (esc sub) "</small>"))
                      "</button>")))
             "</div></div>")))))

(defn- status
  "The line under the tree: the holes still to fill, or the type of the whole form."
  [s]
  (let [tree (:tree s)
        hs (count (t/holes tree))]
    (cond
      @message @message
      (pos? hs) (str hs (if (= 1 hs) " hole" " holes") " to fill. Tap a ? and pick from below.")
      :else (let [r (run/check-type tree)]
              (if (:error r)
                (str "Type error: " (:error r))
                (str ": " (:type r)))))))

(defn- log-html []
  (str/join
    (for [{:keys [src out]} (reverse @log-entries)]
      (str "<div class=\"entry\"><pre class=\"src\">" (esc src) "</pre>"
           "<pre class=\"out\">" (esc out) "</pre></div>"))))

(defn- by-id [id] (js/document.getElementById id))

(defn- set-html! [id html] (set! (.-innerHTML (by-id id)) html))

(defn- render! []
  (let [s @state
        tree (:tree s)]
    (set-html! "tree" (node-html tree [] (:sel s)))
    (set-html! "status" (esc (status s)))
    (set-html! "palette" (palette-html s))
    (set-html! "text" (esc (t/to-text tree)))
    (set-html! "log" (log-html))
    (set! (.-hidden (by-id "text-panel")) (not @show-text?))
    (set! (.-hidden (by-id "log-panel")) (empty? @log-entries))
    ;; Disable the operations that do nothing here (they return the same state).
    (doseq [b (array-seq (js/document.querySelectorAll "[data-op]"))]
      (let [f (get ops (aget (.-dataset b) "op"))]
        (set! (.-disabled b) (identical? s (f s)))))))

(defn- fill! [i]
  (let [item (nth (flat-items @state) i nil)]
    (when item
      (reset! message nil)
      (swap! state t/fill (:node item)))))

(defn- run! []
  (let [tree (:tree @state)]
    (reset! message nil)
    (if (t/complete? tree)
      (let [out (with-out-str (run/eval-text! (pr-str tree)))]
        (swap! log-entries (fn [es] (vec (take-last 20 (conj es {:src (t/to-text tree) :out out}))))))
      (reset! message "Fill the holes before running."))))

(defn- custom! []
  (let [el (by-id "custom")
        text (str/trim (.-value el))]
    (reset! message nil)
    (if (str/blank? text)
      (reset! message "Type a value first.")
      (try
        (swap! state t/fill (t/from-form (read-string text)))
        (set! (.-value el) "")
        (catch :default e
          (reset! message (str "Not a value: " (or (ex-message e) (str e)))))))))

(defn- paste! []
  (let [text (js/prompt "Paste a form, using ? for a hole:")]
    (when (and text (not (str/blank? text)))
      (try
        (swap! state t/set-tree (t/from-form (read-string text)))
        (reset! message nil)
        (catch :default e
          (reset! message (str "Not a form: " (or (ex-message e) (str e)))))))))

(defn- act! [act]
  (let [[kind arg] (str/split act #":" 2)]
    (case kind
      "select" (swap! state t/select (attr->path arg))
      "fill" (fill! (js/parseInt arg 10))
      "op" (when-let [f (get ops arg)] (swap! state f))
      "run" (run!)
      "text" (swap! show-text? not)
      "paste" (paste!)
      "custom" (custom!)
      nil)))

(defn- handle-click [e]
  (let [target (.-target e)
        el (.closest target "[data-act]")
        node (.closest target "[data-p]")]
    (cond
      el (act! (aget (.-dataset el) "act"))
      (and node (.closest node "#tree")) (act! (str "select:" (aget (.-dataset node) "p"))))))

(defn start! []
  (when (by-id "tree")
    (add-watch state ::render (fn [_ _ _ _] (render!)))
    (add-watch log-entries ::render (fn [_ _ _ _] (render!)))
    (add-watch show-text? ::render (fn [_ _ _ _] (render!)))
    (add-watch message ::render (fn [_ _ _ _] (render!)))
    (.addEventListener js/document.body "click" handle-click)
    (render!)))

(start!)
