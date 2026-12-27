(ns lti-model.mobile.tree-test
  (:require [#?(:clj clojure.test :scittle lti-model.testing) :refer :all]
            [lti-model.mobile.tree :as t]))

(defn- st
  "A state for form, with the path sel selected."
  ([form] (t/new-state (t/from-form form)))
  ([form sel] (assoc (st form) :sel sel)))

(deftest from-form-test
  (is (= (t/from-form '(map inc [1 2])) '(map inc [1 2])))
  (testing "? reads as a hole"
    (is (= (t/from-form '(inc ?)) (list 'inc t/hole)))))

(deftest to-text-test
  (is (= "(map inc [1 2 3])" (t/to-text '(map inc [1 2 3]))))
  (is (= "(inc ?)" (t/to-text (list 'inc t/hole))))
  (is (= "(ann ? [Int :-> Int])" (t/to-text (list 'ann t/hole [(symbol "Int") :-> 'Int])))))

(deftest complete?-test
  (is (true? (t/complete? '(inc 1))))
  (is (false? (t/complete? (list 'inc t/hole))))
  (is (false? (t/complete? [1 [t/hole]]))))

(deftest navigation-test
  (let [s (st '(map inc [1 2]))]
    (testing "down goes to the first child, right and left move among siblings"
      (is (= [0] (:sel (t/down s))))
      (is (= [1] (:sel (t/right (t/down s)))))
      (is (= [2] (:sel (t/right (t/right (t/right (t/down s)))))) "stops at the last sibling")
      (is (= [0] (:sel (t/left (t/down s))))))
    (testing "up goes to the parent, and stops at the root"
      (is (= [] (:sel (t/up s)))))))

(deftest up-test
  (is (= [2] (:sel (t/up (t/select (st '(map inc [1 2])) [2 0])))))
  (is (= [] (:sel (t/up (t/select (st '(map inc [1 2])) [2])))))
  (is (= [] (:sel (t/up (st '(map inc [1 2])))))))

(deftest fill-test
  (let [s (t/fill (t/select (st (list 'inc t/hole)) [1]) 2)]
    (is (= (list 'inc 2) (:tree s)))
    (testing "fill is undoable"
      (is (= (list 'inc t/hole) (:tree (t/undo s)))))))

(deftest holes-test
  (let [tree (t/from-form '(let [x ?] (inc ?)))]
    (is (= [[1 1] [2 1]] (t/holes tree)) "[1 1] is x's value, [2 1] the call's argument")
    (testing "next-hole walks in reading order and wraps round"
      (let [s (t/new-state tree)
            s1 (t/next-hole s)
            s2 (t/next-hole s1)
            s3 (t/next-hole s2)]
        (is (= [1 1] (:sel s1)))
        (is (= [2 1] (:sel s2)))
        (is (= [1 1] (:sel s3)))))))

(deftest wrap-test
  (let [s (t/wrap (t/select (st '(inc 1)) [1]))]
    (is (= (list 'inc (list t/hole 1)) (:tree s)))
    (is (= [1 0] (:sel s)) "the new hole is selected")))

(deftest unwrap-test
  (let [s (t/unwrap (t/select (st '(f (g 1 2) 3)) [1]))]
    (is (= '(f g 1 2 3) (:tree s)) "the contents of (g 1 2) are spliced into f, head included")
    (is (= [1] (:sel s)) "the first spliced item is selected"))
  (testing "does nothing at the root"
    (let [s (st '(f 1))] (is (= s (t/unwrap s))))))

(deftest raise-test
  (let [s (t/raise (t/select (st '(inc (dec 1))) [1 1]))]
    (is (= '(inc 1) (:tree s)) "the selected 1 takes the place of (dec 1)")
    (is (= [1] (:sel s)))))

(deftest slurp-barf-test
  (testing "slurp takes the next sibling into the selected form"
    (let [s (t/slurp (t/select (st '(f (g 1) 2 3)) [1]))]
      (is (= '(f (g 1 2) 3) (:tree s)))
      (is (= [1] (:sel s)))))
  (testing "barf pushes the last child out, after the selected form"
    (let [s (t/barf (t/select (st '(f (g 1 2) 3)) [1]))]
      (is (= '(f (g 1) 2 3) (:tree s))))))

(deftest delete-test
  (let [s (t/delete (t/select (st '(inc (dec 1))) [1]))]
    (is (= (list 'inc t/hole) (:tree s)))))

(deftest duplicate-test
  (let [s (t/duplicate (t/select (st '(f 1 2)) [1]))]
    (is (= '(f 1 1 2) (:tree s)))
    (is (= [2] (:sel s)) "the copy is selected")))

(deftest move-test
  (let [s (t/move (t/select (st '(f 1 2 3)) [2]) -1)]
    (is (= '(f 2 1 3) (:tree s)))
    (is (= [1] (:sel s)) "the selection follows the moved node"))
  (testing "the head of a call stays first"
    (is (= '(f 1 2 3) (:tree (t/move (t/select (st '(f 1 2 3)) [1]) -1)))))
  (testing "a vector can move its first item"
    (is (= [2 1] (:tree (t/move (t/select (st [1 2]) [1]) -1))))))

(deftest append-hole-test
  (let [s (t/append-hole (t/select (st '(f 1)) []))]
    (is (= (list 'f 1 t/hole) (:tree s)))
    (is (= [] (:sel s)) "the call stays selected, so another press adds another hole")
    (is (= (list 'f 1 t/hole t/hole) (:tree (t/append-hole s))))))

(deftest undo-redo-test
  (let [s0 (t/new-state (t/from-form '(f 1)))
        s1 (t/fill (t/select s0 [1]) 2)
        s2 (t/fill (t/select s1 [1]) 3)]
    (is (= '(f 3) (:tree s2)))
    (is (= '(f 2) (:tree (t/undo s2))))
    (is (= '(f 1) (:tree (t/undo (t/undo s2)))))
    (is (= '(f 3) (:tree (t/redo (t/undo s2)))))
    (is (= s0 (t/undo (t/new-state (t/from-form '(f 1))))) "undo with nothing to undo is a no-op")))

(deftest locals-in-scope-test
  (let [tree (t/from-form '(fn [x] (let [y 1 z 2] (f y))))]
    (is (= '[x y z] (t/locals-in-scope tree [2 2 1])) "the body of the let sees its binders")
    (is (= '[x] (t/locals-in-scope tree [1]))) ; the vector [x] is a binder list, not a body
    (is (= [] (t/locals-in-scope tree []))))
  (testing "a node's own binders are not in scope for it"
    (is (= [] (t/locals-in-scope (t/from-form '(fn [x] 1)) [])))))

(deftest anon-fn-test
  (testing "the reader's expansion of #(...) reads back as #(...), with % parameters"
    (is (= '(fn* [%] (inc %)) (t/from-form '(fn* [p1__1#] (inc p1__1#)))))
    (is (= '(fn* [%1 %2] (+ %1 %2)) (t/from-form '(fn* [p1__1# p2__2#] (+ p1__1# p2__2#)))))
    (is (= '(fn* [] (42)) (t/from-form '(fn* [] (42)))))
    (is (= '(fn* [%] (inc %)) (t/from-form '(fn* [%1#] (inc %1#)))) "the reader of some hosts names them %1#"))
  (testing "to-text writes #(...), and the text reads back to the same tree"
    (is (= "#(inc %)" (t/to-text '(fn* [%] (inc %)))))
    (is (= "#(+ %1 %2)" (t/to-text '(fn* [%1 %2] (+ %1 %2)))))
    (is (= '(fn* [%] (inc %)) (t/from-form (t/from-form '(fn* [%] (inc %)))))))
  (testing "the children of #(...) are the elements of its call; the parameters are not one"
    (is (= [(symbol "inc") '%] (t/children (t/from-form '(fn* [%] (inc %))))))
    (is (false? (t/anon? '(fn* [x] x))) "a named fn* is an ordinary call"))
  (testing "filling the body of #(...) keeps the parameters"
    (is (= '(fn* [%] (%)) (:tree (t/fill (st '(fn* [%] (?)) [0]) '%)))))
  (testing "% is in scope in the body of #(...)"
    (is (= '[%] (t/locals-in-scope (t/from-form '(fn* [%] (inc %))) [0])))))

(deftest clear-test
  (let [s (st '(map inc [1 2]))]
    (is (= t/hole (:tree (t/set-tree s t/hole))) "the whole form becomes a hole")
    (is (= '(map inc [1 2]) (:tree (t/undo (t/set-tree s t/hole)))) "and clearing can be undone")
    (let [h (t/new-state t/hole)]
      (is (identical? h (t/set-tree h t/hole)) "clearing a hole changes nothing"))))
