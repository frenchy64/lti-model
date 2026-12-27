(ns lti-model.repl.term
  "Terminal handling for the REPL: ANSI colours, raw mode through stty, and the
   terminal width. In the browser (Scittle) there is no terminal: colours are
   dropped and only the printing helpers are kept."
  (:require [clojure.string :as str]
            #?@(:clj [[clojure.java.shell :refer [sh]]])))

#?(:clj (def esc (str (char 27)))
   :scittle (def esc ""))
#?(:clj (def reset-color (str esc "[0m"))
   :scittle (def reset-color ""))
(def colors #?(:clj {:red "[31m" :green "[32m" :yellow "[33m" :cyan "[36m" :bold "[1m" :dim "[2m"}
               :scittle {}))

#?(:clj
   (do
     (defn stty [args]
       (sh "sh" "-c" (str "stty " args " < /dev/tty")))

     (defn enter-raw!
       "Puts the terminal in a mode where keys arrive one at a time and Ctrl-C is
   delivered as a byte rather than a signal. Returns the saved settings, or nil
   when stdin is not a terminal (then input is just read as a pipe)."
       []
       (let [{:keys [exit out]} (sh "sh" "-c" "stty -g < /dev/tty")]
         (when (zero? exit)
           (stty "-icanon -echo -isig min 1 time 0")
           (str/trim out))))

     (defn restore! [saved]
       (when saved
         (sh "sh" "-c" (str "stty " saved " < /dev/tty"))))

     (defn tty-cols
       "Terminal width. Falls back to 80 when unknown (no tty, or a pty with no size)."
       []
       (let [{:keys [exit out]} (sh "sh" "-c" "stty size < /dev/tty")
             cols (when (zero? exit)
                    (some-> (str/split (str/trim out) #"\s+") second parse-long))]
         (if (and cols (pos? cols)) cols 80)))))

(defn visible-len
  "Length of s as shown on the terminal, ignoring SGR colour codes."
  [s]
  (count (str/replace s #"\u001b\[[0-9;]*m" "")))

(defn print-line! [s]
  (println s)
  (flush))
