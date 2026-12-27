(ns lti-model.repl.shortcuts-test
  (:require [#?(:clj clojure.test :scittle lti-model.testing) :refer :all]
            [clojure.string :as str]
            [lti-model.repl.shortcuts :as sc]))

(deftest shortcut-by-key-test
  (is (= "(app |inc 1)" (sc/shortcut-by-key \a)))
  (is (nil? (sc/shortcut-by-key \z))))

(deftest shortcuts-text-test
  (let [text (sc/shortcuts-text)]
    (is (str/includes? text "Alt-a"))
    (is (str/includes? text "(app inc 1)") "the | marker is left out of the listing")))
