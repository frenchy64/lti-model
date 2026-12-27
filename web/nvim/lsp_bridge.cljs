(ns nvim-lti-lsp
  "The lti language server for the Neovim page (web/nvim.html), run in Scittle. Neovim's
   built-in LSP client (web/nvim/lti_lsp.lua) sends each LSP message to the page as JSON, and
   this hands it to lti-model.lsp.server, as the demo in web/lsp.html does. The server's
   replies go back to Neovim the same way, through window.ltiLspToNvim (set by app.js)."
  (:require [lti-model.lsp.server :as server]))

(defonce ^:private srv (atom nil))

(defn- to-nvim!
  "The server's send!: one LSP message, as JSON, for Neovim."
  [msg]
  (js/window.ltiLspToNvim (js/JSON.stringify (clj->js msg))))

(defn- from-nvim!
  "Handles one LSP message from Neovim, given as JSON."
  [json]
  (try
    (server/handle! @srv (js->clj (js/JSON.parse json) :keywordize-keys true))
    (catch :default e
      (js/console.error "lti-lsp:" (or (ex-message e) (str e))))))

(when-not @srv
  (reset! srv (server/new-server {:send! to-nvim!}))
  (aset js/window "ltiLspFromNvim" from-nvim!))
