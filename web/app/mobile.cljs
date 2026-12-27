(ns lti-mobile
  "The phone front end of lti-model's REPL. Instead of a text box, the form is a tree that
   is edited by tapping. A node is selected by tapping it; the toolbar's few operations
   act on the selection (wrap, splice, raise, slurp, barf, duplicate, delete, move); the
   palette fills the selected node. Holes (?) mark the slots still to fill. The tree
   model is src/lti_model/mobile/tree.cljc; the language and checker are the same .cljc
   files the other front ends use."
  (:require [clojure.string :as str]
            [lti-model.core :as lti]
            [lti-model.examples :as ex]
            [lti-model.mobile.tree :as t]
            [lti-model.repl.run :as run]))

(def state
  "The tree editor's state (see lti-model.mobile.tree)."
  (atom (t/new-state (t/from-form '(inc ?)))))

(def log-entries
  "The most recent runs: {:src text :out printed-output}."
  (atom []))

(def fuel
  "The fuel for each check and run: every interrupt check uses one unit. Starts at 100."
  (atom 100))

(def message
  "A message for the status line, such as a read error, or nil."
  (atom nil))

(def show-text?
  "Whether the text view of the form is shown."
  (atom false))

(def tutorial
  "The tutorial: nil when off, else {:step n}, the index of the step to do next."
  (atom nil))

(def tutorial-steps
  "The tutorial's steps, as [form instruction press]. Each form is the tree the step should
   leave, with ? for a hole; a step is done when the tree equals its form. press is the
   button to press: a palette label, \"add\" for + slot, or \"custom\" for the text box."
  [['(let [x ?] ?) "Tap the ? and choose let under Forms. A let gives a name to a value." "let"]
   ['(let [f ?] ?) "Tap x and pick f from Names. f will name our function." "f"]
   ['(let [f (fn [x] ?)] ?) "Tap the ? after f and choose fn. A fn takes a value and returns one." "fn"]
   ['(let [f (fn [y] ?)] ?) "Tap x inside the fn and pick y, its input." "y"]
   ['(let [f (fn [y] (?))] ?) "Tap the ? in the fn body and choose ( ? ). The body is a call." "( ? )"]
   ['(let [f (fn [y] (+ ? ?))] ?) "Tap that ? and choose +. + takes two numbers, so two slots appear." "+"]
   ['(let [f (fn [y] (+ 20 ?))] ?) "Tap the first ? and type 20 in the box above the toolbar, then Enter." "custom"]
   ['(let [f (fn [y] (+ 20 y))] ?) "Tap the second ? and pick y from In scope." "y"]
   ['(let [f (fn [y] (+ 20 y))] (?)) "Tap the let body ? and choose ( ? ). Now we apply map." "( ? )"]
   ['(let [f (fn [y] (+ 20 y))] (map ? ?)) "Tap that ? and choose map. map takes a function and a sequence." "map"]
   ['(let [f (fn [y] (+ 20 y))] (map (?) ?)) "Tap the first ? and choose ( ? ). It will hold comp." "( ? )"]
   ['(let [f (fn [y] (+ 20 y))] (map (comp ? ?) ?)) "Tap the new ? and choose comp. comp takes two functions." "comp"]
   ['(let [f (fn [y] (+ 20 y))] (map (comp f ?) ?)) "Tap the first ? and pick f from In scope." "f"]
   ['(let [f (fn [y] (+ 20 y))] (map (comp f f) ?)) "Tap the second ? and pick f again. (comp f f) applies f twice." "f"]
   ['(let [f (fn [y] (+ 20 y))] (map (comp f f) [])) "Tap the last ? and choose [ ]." "[ ]"]
   ['(let [f (fn [y] (+ 20 y))] (map (comp f f) [? ?])) "Tap the [ of the vector and press + slot twice." "add"]
   ['(let [f (fn [y] (+ 20 y))] (map (comp f f) [1 ?])) "Tap the first ? and choose 1." "1"]
   ['(let [f (fn [y] (+ 20 y))] (map (comp f f) [1 2])) "Tap the last ? and choose 2. Then press Run: it should give (41 42)." "2"]])

(defn- tutorial-done? [] (= (:step @tutorial) (count tutorial-steps)))

(defn- advance!
  "Moves the tutorial on when the tree is what the current step asks for."
  []
  (when-let [{:keys [step]} @tutorial]
    (when (and (< step (count tutorial-steps))
               (= (:tree @state) (t/from-form (first (nth tutorial-steps step)))))
      (swap! tutorial update :step inc))))

(defn- tutorial-html []
  (let [n (count tutorial-steps)
        step (:step @tutorial)]
    (if (>= step n)
      (if (:ran @tutorial)
        "Done: (41 42). Press Stop tutorial to carry on freely."
        "Done! Press Run to see the result.")
      (str "Step " (inc step) " of " n ": " (second (nth tutorial-steps step))))))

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
      (let [[open close] (cond (t/anon? n) ["#(" ")"] (seq? n) ["(" ")"] :else ["[" "]"])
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
   "clear" #(t/set-tree % t/hole)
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
                       {:label "ann" :node (list 'ann t/hole t/hole)}
                       {:label "#( )" :node (list 'fn* ['%] (list t/hole))}]]
             ["Names" (for [n '[x y z f g n xs k]] {:label (str n) :node n})]
             ["Numbers" (for [i (range 10)] {:label (str i) :node i})]
             ["Types" (type-items sel tree)]
             ["Examples"
              (for [e ex/examples]
                {:label (str "▸ " (:name e)) :node (t/from-form (:expr e)) :example e
                 :sub (str "fuel ≈ " (:fuel e))})]
             ["Functions and values"
              (for [[sym ty] (sort-by (comp str key) lti/constant-type)]
                {:label (str sym) :node sym
                 :sub (pr-str (lti/unparse-type ty lti/default-opts))})]])))

(defn- arity
  "The number of arguments a function type takes. An overloaded type takes the smallest."
  [t]
  (case (:op t)
    :Poly (arity (:type t))
    :Scope (arity (:scope t))
    :Fn (count (:dom t))
    :IFn (let [as (keep arity (:methods t))]
           (when (seq as) (apply min as)))
    nil))

(defn- head-position? [tree sel]
  (and (seq sel) (zero? (peek sel))
       (seq? (t/node-at tree (vec (butlast sel))))))

(defn- fill-node!
  "Fills the selected node with node. A constant put in function position also gets one
   hole per argument its type takes (the smallest, for an overloaded one): filling the head
   of (?) with + makes (+ ? ?), keeping any arguments already there."
  [node]
  (let [st @state
        tree (:tree st)
        sel (:sel st)
        n (when (and (symbol? node) (head-position? tree sel))
            (some-> (get lti/constant-type node) arity))]
    (if (and n (pos? n))
      (let [pp (vec (butlast sel))
            parent (t/node-at tree pp)
            args (rest (t/children parent))
            extra (repeat (max 0 (- n (count args))) t/hole)
            new-parent (t/rebuild parent (vec (concat [node] args extra)))]
        (swap! state (fn [s] (-> s
                                 (t/select pp)
                                 (t/fill new-parent)
                                 (t/select (conj pp 0))))))
      (swap! state t/fill node))))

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

(defn- out-of-fuel-text [verb]
  (str "Out of fuel: " verb " used up all " @fuel " fuel. Press +100 or ×2 to give it more."))

(defn- status
  "The line under the tree: the holes still to fill, or the type of the whole form."
  [s]
  (let [tree (:tree s)
        hs (count (t/holes tree))]
    (cond
      @message @message
      (pos? hs) (str hs (if (= 1 hs) " hole" " holes") " to fill. Tap a ? and pick from below.")
      :else (let [r (run/check-type tree @fuel)]
              (cond
                (:out-of-fuel r) (out-of-fuel-text "checking")
                (:error r) (str "Type error: " (:error r))
                :else (str ": " (:type r)))))))

(defn- log-html []
  (str/join
    (for [{:keys [src out]} (reverse @log-entries)]
      (str "<div class=\"entry\"><pre class=\"src\">" (esc src) "</pre>"
           "<pre class=\"out\">" (esc out) "</pre></div>"))))

(defn- by-id [id] (js/document.getElementById id))

(defn- set-html! [id html] (set! (.-innerHTML (by-id id)) html))

(defn- diff-path
  "The path of the first node where a and b differ, or nil when they are equal. A parent
   whose child count differs is itself the difference. Paths are tree paths (t/children)."
  [a b path]
  (let [ca (t/children a), cb (t/children b)]
    (cond
      (= a b) nil
      (and (seq? a) (seq? b) (not= (count ca) (count cb)) (= t/hole (first ca)))
      (conj path 0)
      (and (or (seq? a) (vector? a))
           (= (seq? a) (seq? b)) (= (vector? a) (vector? b))
           (= (count ca) (count cb)))
      (some (fn [i] (diff-path (nth ca i) (nth cb i) (conj path i))) (range (count ca)))
      :else path)))

(defn- qs [sel] (js/document.querySelector sel))

(defn- chip-el [label]
  (some (fn [b] (when (= label (.-textContent (.-firstChild b))) b))
        (array-seq (js/document.querySelectorAll "#palette .chip"))))

(defn- press-els [press]
  (case press
    "add" [(qs "[data-act='op:add']")]
    "custom" [(by-id "custom") (qs "#custom-row button")]
    [(chip-el press)]))

(defn- tree-el [path]
  (qs (str "#tree [data-p=\"" (path->attr path) "\"]")))

(defn- step-target
  "What the tutorial wants pressed now: {:stage :sel :els [...]} to select a piece first,
   {:stage :press :els [...]} for the button, or {:stage :done ...} for Run."
  [s]
  (let [i (:step @tutorial)]
    (cond
      (nil? @tutorial) nil
      (>= i (count tutorial-steps))
      (if (:ran @tutorial)
        {:stage :done :els []}
        {:stage :done :els [(qs "[data-act='run']")]})
      :else
      (let [[form _ press] (nth tutorial-steps i)
            prev (if (zero? i) t/hole (t/from-form (first (nth tutorial-steps (dec i)))))
            path (or (diff-path prev (t/from-form form) []) [])]
        (if (= (:sel s) path)
          {:stage :press :els (press-els press)}
          {:stage :sel :els [(tree-el path)]})))))

(def tut-els
  "The elements the tutorial lets the user press. Clicks elsewhere are ignored."
  (atom []))

(def tut-arrow
  "The arrow's target element and stage, or nil."
  (atom nil))

(defn- position-arrow! []
  (let [arrow (by-id "tut-arrow")
        {:keys [el stage]} @tut-arrow]
    (if (some? el)
      (let [r (.getBoundingClientRect el)
            above? (> (.-top r) 90)]
        (set! (.-hidden arrow) false)
        (set! (.-className arrow) (if above? "above" "below"))
        (set! (.-textContent arrow)
              (case stage
                :sel "1 · Click here"
                :press "2 · Click here"
                "Click here"))
        (aset (.-style arrow) "left" (str (+ (.-left r) (/ (.-width r) 2)) "px"))
        (aset (.-style arrow) "top" (str (if above? (- (.-top r) 10) (+ (.-bottom r) 10)) "px")))
      (set! (.-hidden arrow) true))))

(defn- apply-tutorial!
  "Highlights what the tutorial asks for, and disables the rest of the page except Stop."
  [s]
  (let [info (step-target s)
        els (vec (filter some? (:els info)))
        active? (some? @tutorial)
        body-classes (.-classList js/document.body)
        stop (qs "[data-act='tut:stop']")]
    (reset! tut-els els)
    (reset! tut-arrow (when (seq els) {:el (first els) :stage (:stage info)}))
    (if active? (.add body-classes "tut") (.remove body-classes "tut"))
    (doseq [b (array-seq (js/document.querySelectorAll ".tut-target"))]
      (.remove (.-classList b) "tut-target"))
    (doseq [e els] (.add (.-classList e) "tut-target"))
    (doseq [b (array-seq (js/document.querySelectorAll "button"))]
      (cond active? (set! (.-disabled b) (not (or (some #(identical? % b) els)
                                                  (identical? b stop))))
            (nil? (aget (.-dataset b) "op")) (set! (.-disabled b) false)))
    (when-let [e (first els)] (.scrollIntoView e #js {:block "nearest"}))
    (position-arrow!)))

(defn- allowed-click? [hit]
  (or (nil? @tutorial)
      (some #(identical? % hit) @tut-els)
      (= "tut:stop" (aget (.-dataset hit) "act"))))

(defn- render! []
  (let [s @state
        tree (:tree s)]
    (set-html! "tree" (node-html tree [] (:sel s)))
    (set-html! "status" (esc (status s)))
    (set-html! "palette" (palette-html s))
    (set-html! "text" (esc (t/to-text tree)))
    (set-html! "fuel-value" (str @fuel))
    (set-html! "log" (log-html))
    (set! (.-hidden (by-id "tutorial")) (nil? @tutorial))
    (set-html! "tutorial-text" (esc (when @tutorial (tutorial-html))))
    (set! (.-hidden (by-id "text-panel")) (not @show-text?))
    (set! (.-hidden (by-id "log-panel")) (empty? @log-entries))
    (set! (.-hidden (by-id "log-grip")) (empty? @log-entries))
    (set! (.-hidden (by-id "text-grip")) (not @show-text?))
    ;; Disable the operations that do nothing here (they return the same state).
    (doseq [b (array-seq (js/document.querySelectorAll "[data-op]"))]
      (let [f (get ops (aget (.-dataset b) "op"))]
        (set! (.-disabled b) (identical? s (f s)))))
    (apply-tutorial! s)))

(defn- fill! [i]
  (let [item (nth (flat-items @state) i nil)]
    (when item
      (reset! message nil)
      (fill-node! (:node item))
      (when-let [e (:example item)]
        (let [need (:fuel e)
              short? (or (string? need) (< @fuel need))]
          (reset! message
                  (str (:explanation e) " It needs about " need " fuel"
                       (if short?
                         (str ", and you have " @fuel ". Press ×2 or +100 for more.")
                         "."))))))))

(defn- run! []
  (let [tree (:tree @state)]
    (reset! message nil)
    (if (t/complete? tree)
      (let [r (run/run-with-fuel tree @fuel)
            out (if (:out-of-fuel r)
                  (out-of-fuel-text "running")
                  (with-out-str (run/show-result! r)))]
        (swap! log-entries (fn [es] (vec (take-last 20 (conj es {:src (t/to-text tree) :out out})))))
        (when (and @tutorial (tutorial-done?))
          (swap! tutorial assoc :ran true)))
      (reset! message "Fill the holes before running."))))

(defn- custom! []
  (let [el (by-id "custom")
        text (str/trim (.-value el))]
    (reset! message nil)
    (if (str/blank? text)
      (reset! message "Type a value first.")
      (try
        (fill-node! (t/from-form (read-string text)))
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

(defn- tutorial-act! [arg]
  (case arg
    "start" (do (reset! message nil)
                (swap! state t/set-tree t/hole)
                (reset! tutorial {:step 0}))
    "stop" (reset! tutorial nil)
    nil))

(defn- fuel-act! [arg]
  (swap! fuel (fn [f]
                (case arg
                  "+100" (+ f 100)
                  "-100" (max 1 (- f 100))
                  "x2" (* f 2)
                  "d2" (max 1 (quot f 2))
                  f))))

(defn- act! [act]
  (let [[kind arg] (str/split act #":" 2)]
    (case kind
      "fuel" (fuel-act! arg)
      "tut" (tutorial-act! arg)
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
        node (.closest target "[data-p]")
        hit (cond el el
                  (and node (.closest node "#tree")) node
                  :else nil)]
    (when (and hit (allowed-click? hit))
      (if el
        (act! (aget (.-dataset el) "act"))
        (act! (str "select:" (aget (.-dataset node) "p")))))))

(defn start! []
  (when (by-id "tree")
    (add-watch state ::render (fn [_ _ _ _] (advance!) (render!)))
    (add-watch tutorial ::render (fn [_ _ _ _] (render!)))
    (add-watch log-entries ::render (fn [_ _ _ _] (render!)))
    (add-watch show-text? ::render (fn [_ _ _ _] (render!)))
    (add-watch message ::render (fn [_ _ _ _] (render!)))
    ;; Changing the fuel rechecks the form, and reruns it if it has been run before.
    (add-watch fuel ::fuel (fn [_ _ old new]
                             (when (and (not= old new)
                                        (seq @log-entries)
                                        (t/complete? (:tree @state)))
                               (run!))
                             (render!)))
    (.addEventListener js/document.body "click" handle-click)
    (.addEventListener (by-id "custom") "keydown"
                       (fn [e]
                         (when (and (= "Enter" (.-key e)) (allowed-click? (by-id "custom")))
                           (.preventDefault e)
                           (act! "custom"))))
    (.addEventListener js/document "scroll" (fn [_] (position-arrow!)) true)
    (.addEventListener js/window "resize" (fn [_] (position-arrow!)))
    (render!)))

(start!)
