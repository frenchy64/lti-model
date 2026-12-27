(ns lti-model.repl.history
  "Submissions kept across sessions, one EDN string per line (so multi-line
   submissions fit on one line)."
  (:require [clojure.edn :as edn]
            [clojure.string :as str]
            [clojure.java.io :as io]))

(def default-file
  "The history file, relative to the working directory, which the bb task sets
   to the repo root."
  ".lti-repl-history")

(defn load-history
  "The submissions saved in file, oldest first. Empty when there is no file.
   Lines that do not read as strings are skipped."
  ([] (load-history default-file))
  ([file]
   (let [f (io/file file)]
     (if (.exists f)
       (vec (for [line (str/split-lines (slurp f))
                  :let [s (try (edn/read-string line) (catch Exception _ nil))]
                  :when (string? s)]
              s))
       []))))

(defn save-history!
  "Appends text to file as one EDN string."
  ([text] (save-history! default-file text))
  ([file text]
   (spit file (str (pr-str text) "\n") :append true)))
