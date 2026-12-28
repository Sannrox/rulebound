# Install and editor diagnostics

## Install from source

```sh
cargo install --path . --locked
```

- The binary runs from any directory. `prove` finds the backend through the `BACKEND` variable as a verifier inside the source directory it was built from, or as an installed command.
- The reviewed companions are part of the binary. After a change under `proofs/`, install again. A new file must also be listed in `COMPANIONS` in `src/verifier.rs`, and a test fails if it is not.

## Diagnostics in an editor

`check` stops at the first fault and prints it as `file:line:column: message`, which editors with a list of build errors can read. For an editor with `makeprg` and `errorformat`:

```vim
let &makeprg = 'rulebound check %:S'
let &errorformat = '%f:%l:%c: %m,%-G%.%#'
```

`:make` then jumps to the first type fault, syntax fault or failing example. Fix it and run again for the next. An example that breaks a guarantee is shown at the guarantee.

- `check` takes a few milliseconds, so it can run on every save.
- `test` and `prove` name the line inside the message and no file, so this format does not pick them up. Read them in the terminal, or use `--json`.
