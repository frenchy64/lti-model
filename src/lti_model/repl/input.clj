(ns lti-model.repl.input
  "Reads one submission from the terminal: a line editor driven by keys, with
   history recall and Alt-key templates. A submission may span several lines
   while its form is unfinished."
  (:require [clojure.string :as str]
            [lti-model.repl.editor :as ed]
            [lti-model.repl.forms :as forms]
            [lti-model.repl.keys :as keys]
            [lti-model.repl.shortcuts :as sc]
            [lti-model.repl.term :as term]))

(defn read-input
  "Reads one submission (possibly several lines) from the key queue q. history
   is a vector of earlier submissions, for Up/Down. Returns the text, or
   keys/eof-marker at end of input."
  [q history]
  (let [st (atom (ed/new-state (term/tty-cols)))]
    (ed/render! st)
    (loop [hpos nil saved ""]
      (let [[kind arg] (keys/read-key q)
            {:keys [buf cur]} @st]
        (case kind
          :eof (do (print "\r\n") (flush) keys/eof-marker)

          :char (do (swap! st ed/insert arg) (ed/render! st) (recur nil saved))
          :backspace (do (swap! st ed/backspace) (ed/render! st) (recur nil saved))
          :delete (do (swap! st ed/delete-at) (ed/render! st) (recur nil saved))

          :ctrl-d (if (str/blank? buf)
                    (do (print "\r\n") (flush) keys/eof-marker)
                    (do (swap! st ed/delete-at) (ed/render! st) (recur nil saved)))

          :enter
          (cond
            (or (str/blank? buf) (str/starts-with? buf ":") (forms/complete? buf))
            (do (ed/finish-line! st) buf)

            :else
            (do (swap! st ed/insert "\n") (ed/render! st) (recur nil saved)))

          :ctrl-c
          (do (if (str/blank? buf)
                (do (ed/finish-line! st)
                    (term/print-line! "(Ctrl-D or :quit to leave)"))
                (ed/finish-line! st))
              (reset! st (ed/new-state (term/tty-cols)))
              (ed/render! st)
              (recur nil saved))

          :left (do (swap! st assoc :cur (max 0 (dec cur))) (ed/render! st) (recur hpos saved))
          :right (do (swap! st assoc :cur (min (count buf) (inc cur))) (ed/render! st) (recur hpos saved))
          :home (do (swap! st assoc :cur 0) (ed/render! st) (recur hpos saved))
          :end (do (swap! st assoc :cur (count buf)) (ed/render! st) (recur hpos saved))

          :kill-word-back (do (swap! st ed/kill-word-back) (ed/render! st) (recur nil saved))

          :kill-to-start (do (swap! st (fn [s] (assoc s :buf (subs buf cur) :cur 0)))
                             (ed/render! st) (recur nil saved))

          :up (if (empty? history)
                (recur hpos saved)
                (let [np (if hpos (max 0 (dec hpos)) (dec (count history)))]
                  (swap! st #(assoc % :buf (history np) :cur (count (history np))))
                  (ed/render! st)
                  (recur np (if hpos saved buf))))

          :down (cond
                  (nil? hpos) (recur hpos saved)
                  (>= (inc hpos) (count history)) (do (swap! st #(assoc % :buf saved :cur (count saved)))
                                                      (ed/render! st) (recur nil saved))
                  :else (let [np (inc hpos)]
                          (swap! st #(assoc % :buf (history np) :cur (count (history np))))
                          (ed/render! st) (recur np saved)))

          :alt (if-let [template (sc/shortcut-by-key arg)]
                 (do (swap! st ed/insert-template template) (ed/render! st) (recur nil saved))
                 (recur hpos saved))

          ;; :ignore and anything unrecognised
          (recur hpos saved))))))
