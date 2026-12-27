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

## License

Copyright © 2018 Ambrose Bonnaire-Sergeant

Distributed under the Eclipse Public License either version 1.0 or (at
your option) any later version.
