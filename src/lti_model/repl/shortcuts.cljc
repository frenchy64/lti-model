(ns lti-model.repl.shortcuts
  "Alt-<letter> templates. A `|` in a template marks where the cursor goes."
  (:require [clojure.string :as str]
            #?@(:scittle [[goog.string :refer [format]]])))

(def shortcuts
  [[\a "app"    "(app |inc 1)"                     "apply a function to an argument"]
   [\f "fn"     "(fn [|x] x)"                      "anonymous function (type inferred from use)"]
   [\i "ann"    "(ann |(fn [x] x) [Int :-> Int])"  "annotate a form with a type"]
   [\l "let"    "(let [|x 1] x)"                   "local binding"]
   [\m "map"    "(map |inc [1 2 3])"               "map a function over a sequence"]
   [\r "reduce" "(reduce |+ 0 [1 2 3])"            "fold a sequence"]
   [\c "comp"   "(comp |inc inc)"                  "compose functions"]
   [\p "partial" "(partial |+ 1)"                  "partially apply a function"]
   [\d "app2"   "(app2 |+ 1 2)"                    "apply a two-argument function"]
   [\v "vector" "[|1 2 3]"                         "sequence literal"]])

(def shortcut-by-key
  (into {} (map (fn [[k _ template _]] [k template])) shortcuts))

(defn shortcuts-text []
  (str/join
    "\n"
    (cons "Alt-<key> inserts a template; the cursor lands on the | slot:"
          (for [[k name template desc] shortcuts]
            (format "  Alt-%s  %-8s %-34s %s" k name (str/replace template "|" "") desc)))))
