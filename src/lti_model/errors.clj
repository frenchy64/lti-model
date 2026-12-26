; Human-readable reports for type errors raised by the checker.
;
; A report has a headline saying what went wrong, the source form with a caret
; under the innermost subexpression being checked, and the types involved.
(ns lti-model.errors
  (:require [clojure.string :as str]
            [lti-model.flow :as flow]
            [lti-model.util :as u]))

(def ^:private wild-str "?")

(defn- delimiter? [c]
  (or (nil? c) (Character/isWhitespace (char c)) (contains? #{\( \) \[ \] \{ \}} c)))

(defn- first-line [s]
  (first (str/split-lines (or s ""))))

(defn- headline [ex data]
  (let [{::u/keys [function actual expected]} data]
    (cond
      function
      (str "Could not apply a function of type " function " to these arguments.")

      (and actual expected)
      (str "This expression has type " actual ", but the surrounding expression expects "
           expected ".")

      :else (first-line (ex-message ex)))))

(defn- token-index
  "Index of the first occurrence of `part` in `src` that is not inside a longer token."
  [src part]
  (loop [from 0]
    (u/check-interrupt!)
    (when-let [i (str/index-of src part from)]
      (let [before (when (pos? i) (.charAt ^String src (dec i)))
            after-i (+ i (count part))
            after (when (< after-i (count src)) (.charAt ^String src after-i))]
        (if (and (delimiter? before) (delimiter? after))
          i
          (recur (inc i)))))))

(defn- caret-lines
  "The source form with a line of carets under `loc`, or nil if loc is not found in it."
  [top loc]
  (let [src (pr-str top)
        part (pr-str loc)
        idx (or (token-index src part) (str/index-of src part))]
    (when idx
      [src (str (str/join (repeat idx \space))
                (str/join (repeat (count part) \^)))])))

(defn- details
  [{::u/keys [function arguments expected actual]}]
  (concat
    (when function
      (concat
        [(str "Function: " function)]
        (when (seq arguments)
          (cons "Arguments:"
                (for [[form t] arguments]
                  (str "  " (pr-str form) " : " t))))))
    (when (and expected (not actual) (not= wild-str (str expected)))
      [(str "Expected: " expected)])))

(defn- flow-lines
  "The data flow diagram for a failed application of a polymorphic function, or nil."
  [data]
  (let [{::u/keys [function arguments expected]} data]
    (when (and function (seq arguments))
      (when-let [d (flow/data-flow-diagram function (map second arguments)
                                           (when-not (= '? expected) expected))]
        (into ["" "Data flow:"] (str/split-lines (flow/render-data-flow d)))))))

(defn format-type-error
  "Explains a type error raised while checking the top-level form `top`.
   `ex` is the ExceptionInfo the checker threw."
  [top ex]
  (u/check-interrupt!)
  (let [data (ex-data ex)
        loc (::u/loc data)
        lines (cond-> [(headline ex data)]
                loc (into (when-let [[src caret] (caret-lines top loc)]
                            ["" (str "  " src) (str "  " caret)]))
                :always (into (let [ds (vec (details data))]
                                (when (seq ds) (into [""] ds))))
                :always (into (flow-lines data)))]
    (str/join "\n" lines)))
