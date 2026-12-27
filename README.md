# lti-model

[REPL web app](https://frenchy64.github.io/lti-model/)
[LSP web app](https://frenchy64.github.io/lti-model/lsp.html)

## Language server

`script/lti-lsp` runs a language server for the external language over stdio (LSP). It
type checks each top-level form as the REPL does, without evaluating it, and publishes the
type of each well-typed form, or the error of each ill-typed one. Point your editor's LSP
client at `script/lti-lsp`. It runs under babashka; on the JVM, run
`lein run -m lti-model.lsp.stdio`.

The server core, `lti-model.lsp.server`, has no transport and is written in `.cljc`, so the
same code can later run in the browser.

## Neovim

The server runs inside your project's running nREPL, so start one first (for example `lein repl`
in the repo root). It writes `.nrepl-port`, which `script/lti-lsp` reads. Then load
`nvim/lti_lsp.lua` from your `init.lua` (or run `:luafile nvim/lti_lsp.lua` to try it). It
needs Neovim 0.11 or later, and maps `*.lti` files to the `lti` filetype.

Open `nvim/example.lti` to check it. `:checkhealth vim.lsp` should list `lti-lsp` as attached,
and the call on line 9 should have an error diagnostic. `:log lsp` shows the messages.
If the server cannot find `.nrepl-port`, it reports the directory it looked in.

## License

Copyright © 2018 Ambrose Bonnaire-Sergeant

Distributed under the Eclipse Public License either version 1.0 or (at
your option) any later version.
