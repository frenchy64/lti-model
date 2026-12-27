# Working with the running Clojure system

A Clojure nREPL is usually already running for this project, on the port in `.nrepl-port` at the repo root. Use it. Do not start a new `clojure`/`java` process to evaluate code or run tests: starting one is slow. The language server (`script/lti-lsp`) also runs inside this nREPL, so the nREPL must be up for it to work.

Evaluate code in the running system with:

```
bb repl --connect "localhost:$(cat .nrepl-port)" -e '(...)'
```

For longer code, put it in a file in `./scratchpad` and pass `-e "$(cat scratchpad/file.clj)"`.

## Experimenting with files

`./scratchpad` is on the classpath of the running REPL (the `:scratchpad` alias in `deps.edn`, which `script/repl` uses). Put experiment namespaces there and `require` them from the REPL, instead of evaluating everything with `-e`. For example, `scratchpad/my/experiment.clj` is `my.experiment`. The directory is gitignored.

Restart the REPL after changing `deps.edn`, since the classpath is fixed when it starts.

- Keep namespaces well contained so they do not clash with the project's own namespaces or with each other. Use a distinctive prefix, such as `scratch.<topic>`.
- Avoid global side effects that change the behaviour of the project's tests, which run in the same JVM as the REPL.
- Remove what you added when you are done, with `remove-ns`, and delete the files you no longer need.

Things to know when using it:

- Reload what you changed: `(require 'lti-model.lsp.stdio :reload)`. Reloading does not remove vars that were deleted from a file, so `ns-unmap` them, or the old tests still run.
- The language server's entry point is `lti-model.lsp.nrepl`, which runs in babashka and is not loaded in the REPL. The code it evaluates in the REPL is `lti-model.lsp.stdio/serve!`, so after changing `stdio` or `server`, reload them in the REPL before testing the server.
- A namespace that failed to load can be left half-defined. Later loads then fail with misleading errors such as "No namespace: ...". Use `remove-ns` to get a clean state.
