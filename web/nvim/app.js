// Runs Neovim (WASM) behind a Monaco editor, opens example.lti, and connects Neovim's built-in
// LSP client to the lti language server, which runs in Scittle (lsp_bridge.cljs).
// Neovim is the real Neovim build from @monaco-neovim-wasm/wasm-async: no plugins are added.
// Bundled by script/web-fetch-nvim into app.bundle.js.
import * as monaco from "monaco-editor";
import { createMonacoNeovim } from "@monaco-neovim-wasm/wasm-async";

const status = document.getElementById("status");
const setStatus = (text, warn) => {
  status.textContent = text;
  status.style.color = warn ? "#c01c28" : "";
};

// Monaco runs its editor worker from the bundled copy.
self.MonacoEnvironment = {
  getWorker: () => new Worker(new URL("./editor.worker.js", import.meta.url), { type: "module" }),
};

monaco.languages.register({ id: "lti", extensions: [".lti"] });

const example = await fetch(new URL("./example.lti", import.meta.url)).then((r) => r.text());
const startupLua = await fetch(new URL("./lti_lsp.lua", import.meta.url)).then((r) => r.text());

const editor = monaco.editor.create(document.getElementById("editor"), {
  value: example,
  language: "lti",
  automaticLayout: true,
});

const nvim = createMonacoNeovim(editor, {
  seedLines: example.split("\n"),
  seedName: "example.lti",
  seedFiletype: "lti",
  // In normal mode the lib forwards Ctrl keys only from a fixed default set (f b d u e y v),
  // so Ctrl+W (window commands such as <C-w>d) and others were dropped. List the ones to forward.
  ctrlKeysForNormalMode: ["a", "b", "d", "e", "f", "g", "h", "j", "k", "l", "o", "r", "u", "v", "w", "x", "y", "z"],
  startupLua,
  wasmPath: new URL("./assets/nvim-asyncify.wasm", import.meta.url).href,
  runtimePath: new URL("./assets/nvim-runtime.tar.gz", import.meta.url).href,
  workerUrl: new URL("./assets/nvimWorkerAsyncify.worker.js", import.meta.url),
  status: setStatus,
  // Neovim's command line (after ":") and messages are not drawn by the lib, so show them here.
  onCmdline: (text) => (document.getElementById("cmdline").textContent = text ?? ""),
  onMessage: (text) => (document.getElementById("messages").textContent = text ?? ""),
  onStartError: (message) => setStatus(`Neovim failed to start: ${message ?? "unknown error"}`, true),
  onExit: (code, lastStderr) => setStatus(`Neovim exited (${code}) ${lastStderr ?? ""}`, true),
});

// Neovim -> server: the Lua client sends each message with rpcnotify("lti_lsp_out", json).
// The session calls handlers.onNotify for every notification, so wrap it to catch ours.
// Messages that arrive before the language server has loaded are queued.
const queued = [];
const connectSession = () => {
  const handlers = nvim.getSession().init.handlers;
  const onNotify = handlers.onNotify;
  handlers.onNotify = (method, params) => {
    if (method !== "lti_lsp_out") return onNotify?.(method, params);
    if (window.ltiLspFromNvim) window.ltiLspFromNvim(params[0]);
    else queued.push(params[0]);
  };
};

// Server -> Neovim: the server's replies are delivered to the Lua client, which resolves
// the request or publishes the diagnostics.
window.ltiLspToNvim = (json) =>
  nvim.execLua("local json = ...\n_G.lti_lsp_deliver(json)", [json]).catch((e) => {
    console.error("lti-lsp delivery failed:", e);
  });

// Neovim starts at once. The language server (lsp_bridge.cljs, loaded by Scittle) is
// waited for in the background, and the messages Neovim sent meanwhile are then handed over.
nvim.start().then(
  () => {
    connectSession();
    setStatus("Neovim ready. Open file: example.lti. Starting the lti language server…");
    waitForServer().then(
      () => {
        queued.splice(0).forEach((json) => window.ltiLspFromNvim(json));
        setStatus("Neovim ready. Open file: example.lti. Language server: lti-model");
      },
      (e) => setStatus(`Neovim ready, but the lti language server did not load: ${e.message}`, true),
    );
  },
  (e) => setStatus(`Neovim failed to start: ${e?.message ?? e}`, true),
);
window.nvim = nvim; // for inspection from the browser console

function waitForServer() {
  return new Promise((resolve, reject) => {
    const started = Date.now();
    const check = () => {
      if (typeof window.ltiLspFromNvim === "function") return resolve();
      if (Date.now() - started > 20000) return reject(new Error("timed out (see the browser console)"));
      setTimeout(check, 50);
    };
    check();
  });
}
