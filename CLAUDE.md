# Working with the running Clojure system

A Clojure nREPL is usually already running for this project, started with `lein repl`, on the port in `.nrepl-port` at the repo root. Use it. Do not start a new `lein`/`clojure`/`clj` JVM to evaluate code or run tests: starting one is slow.

Evaluate code in the running system with:

```
bb repl --connect "localhost:$(cat .nrepl-port)" -e '(...)'
```

For longer code, put it in a file in the scratchpad and pass `-e "$(cat file.clj)"`.

## Experimenting with files on the classpath

`./scratchpad` is on the classpath of the REPL when it is started with the `scratchpad` profile in `project.clj`, i.e. `lein with-profile +scratchpad repl`. Typed Clojure needs real files on the classpath to check them, so put experiment namespaces there and `require` them from the REPL, instead of evaluating everything with `-e`. For example, `scratchpad/my/experiment.clj` is `my.experiment`.

If the running REPL was started without the profile, `./scratchpad` is not on its classpath. Ask the user to restart it with the profile rather than starting one yourself.

- Keep namespaces well contained so they do not clash with the project's own namespaces or with each other. Use a distinctive prefix, such as `scratch.<topic>`.
- Avoid global side effects that change the semantics of normal unit tests: do not redefine checker behaviour, install extensions, or change global state that other namespaces rely on. Tests run in the same JVM as the REPL.
- Registering your own extensions under your own keywords or namespace is fine, for example a `defuspecial` for a function in your scratch namespace.
- Remove what you added when you are done, with `remove-ns`, and delete the files you no longer need.
- Long-running experiments can be cancelled with a thread interrupt. The type checker polls for interrupts (`lti-model.util/check-interrupt!`) at its main entry points, so interrupting the evaluating thread stops the check with an `InterruptedException`. When an experiment runs away or is no longer needed, interrupt its thread rather than killing the REPL. Use `(.interrupt thread)` on the thread running the evaluation, and clean up with `remove-ns` as above.

Things to know when using it:

- Reload what you changed: `(require 'ns.name :reload)`. Reloading does not remove vars that were deleted from a file, so `ns-unmap` them, or the old tests still run.
- A namespace that failed to load can be left half-defined. Later loads then fail with misleading errors such as "No namespace: ...". Use `remove-ns` to get a clean state.
