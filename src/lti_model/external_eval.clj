; dummy namespace to evaluate internal language forms in
(ns lti-model.external-eval
  (:refer-clojure :only [fn + +' inc inc' comp every-pred
                         map partial reduce
                         ; additional special forms for external lang
                         let
                         ])
  (:require [lti-model.util :as u]))

; Each op polls for thread interrupts, so an evaluation can be cancelled.
(clojure.core/defmacro ann [e t] `(do (u/check-interrupt!) ~e))
(def app (fn [f x] (u/check-interrupt!) (clojure.core/apply f [x])))
(def appid app)
(def app0 (fn [f] (u/check-interrupt!) (f)))
(def app2 (fn [f x y] (u/check-interrupt!) (clojure.core/apply f [x y])))
(def id (fn [x] (u/check-interrupt!) (clojure.core/identity x)))
(def mapT (fn [f] (u/check-interrupt!) (map f)))
(def intoT (fn [to xform from] (u/check-interrupt!) (clojure.core/into to xform from)))
