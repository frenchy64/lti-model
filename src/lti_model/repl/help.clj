(ns lti-model.repl.help
  "The text the REPL prints for its welcome, :help, and :types."
  (:require [clojure.string :as str]
            [lti-model.core :as lti]
            [lti-model.repl.term :as term]))

(def welcome
  (str/join
    "\n"
    ["lti-model: a typed Clojure-like language. Every form is type checked before",
     "it runs. Results print below the form: \": Type\" then \"=> value\". Type",
     "errors print below the form too, and explain what was expected.",
     "",
     "  (inc 1)                          => 2",
     "  (app inc 1)                      apply a function value to an argument",
     "  (map inc [1 2 3])                sequences are vectors; map, reduce, mapT, intoT",
     "  (fn [x] (inc x))                 anonymous function; its type comes from its use",
     "  (ann (fn [x] x) [Int :-> Int])   annotate a form with a type",
     "  (let [x 1] (+ x x))              local bindings",
     "  (comp inc inc)                   composition, partial, id, app0, app2, every-pred",
     "",
     "Types: Int, Num, Str, Any, Nothing, (Seq T), [A B :-> R] functions, (IFn ...),",
     "(U A B) unions, (I A B) intersections, (All [a] T) polymorphism, (Rec [a] T)",
     "recursion. In an (ann e T), ? means \"infer this part\".",
     "",
     "Commands: :help  :shortcuts  :types  :elab [on|off]  :step  :reload  :quit",
     "Ctrl-C interrupts type checking or evaluation. Ctrl-D quits on an empty line.",
     "Up/Down recall earlier forms. Enter adds a line while a form is unfinished."]))

(defn types-text []
  (str/join
    "\n"
    (for [[sym t] (sort-by key lti/constant-type)]
      (format "  %-10s : %s" sym (pr-str (lti/unparse-type t lti/default-opts))))))

(defn print-help! []
  (term/print-line! welcome))
