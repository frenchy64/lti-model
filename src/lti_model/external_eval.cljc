; dummy namespace to evaluate internal language forms in
(ns lti-model.external-eval
  (:refer-clojure :only [fn + +' inc inc' comp every-pred
                         map partial reduce
                         ; additional special forms for external lang
                         let
                         ])
  (:require [lti-model.util :as u]))

; Each op takes the opts of the evaluation first, and polls its interrupt flag
; (see u/check-interrupt!), so an evaluation can be cancelled. eval-with-opts
; binds the ops to the opts of the evaluation; the unprefixed names are the same
; ops with no opts (no flag).
(def app-with (fn [opts f x] (u/check-interrupt! opts) (clojure.core/apply f [x])))
(def app0-with (fn [opts f] (u/check-interrupt! opts) (f)))
(def app2-with (fn [opts f x y] (u/check-interrupt! opts) (clojure.core/apply f [x y])))
(def id-with (fn [opts x] (u/check-interrupt! opts) (clojure.core/identity x)))
(def mapT-with (fn [opts f] (u/check-interrupt! opts) (map f)))
(def intoT-with (fn [opts to xform from] (u/check-interrupt! opts) (clojure.core/into to xform from)))

; (ann e t) checks the interrupt flag, then evaluates e. It expands to a reference
; to the opts that eval-with-opts binds as __opts.
(clojure.core/defmacro ann [e t] `(do (u/check-interrupt! ~'__opts) ~e))

(def app (partial app-with nil))
(def appid app)
(def app0 (partial app0-with nil))
(def app2 (partial app2-with nil))
(def id (partial id-with nil))
(def mapT (partial mapT-with nil))
(def intoT (partial intoT-with nil))

; Evaluates form in this namespace, with the ops bound to opts.
(def eval-with-opts

  (fn [form opts]
    (let [f (clojure.core/eval
              `(fn [~'__opts]
                 (let [~'app (partial app-with ~'__opts)
                       ~'appid (partial app-with ~'__opts)
                       ~'app0 (partial app0-with ~'__opts)
                       ~'app2 (partial app2-with ~'__opts)
                       ~'id (partial id-with ~'__opts)
                       ~'mapT (partial mapT-with ~'__opts)
                       ~'intoT (partial intoT-with ~'__opts)]
                   ~form)))]
      (f opts))))
