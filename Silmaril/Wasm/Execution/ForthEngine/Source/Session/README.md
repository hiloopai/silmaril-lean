# Loading and reusing compiled Forth words

This client combines the [resident compiler](../README.md) with
[Core sessions](../../Session/README.md). Use the same word table and
bounds as the [checked module builder](../../Module/Build/README.md).
Compile with `Source.compile words text bounds.code.toNat`.

## Client protocol

The [batches](Defs.lean) consist of ordinary `Session.Engine.Cmd` values.

1. Submit `prepare r registered` to one ready instance. Registered mode
   first calls `initialize`. Both modes then reset the VM and append
   `r.code` in order. Use `load r` to replace a program without repeating
   initialization.
2. Resolve `enter? r name inputs`. Use `none` for main and `some "name"`
   for the latest case-insensitive binding. An unknown name gives no
   batch. Inputs are pushed deepest first, above the existing stack.
   The successful entry clears saved return addresses.
3. Use the current store for ordinary `run`, `drive`, `step` or inspection
   calls. Another entry reuses both the resident program and earlier results.

[`setup?`](Exec.lean) uses the existing bounded named Core invocation
runner. Only an i32 zero advances a setup batch. Inspection results and
a normal halt have different meanings and should normally be handled
outside setup. The three outcomes have different recovery rules.

| Result | Meaning |
| --- | --- |
| `some (t, .ready)` | Every command returned zero. Continue from `t`. |
| `some (t, .stopped reply pending)` | Inspect the raw reply and use `t` for the next call. The first command in `pending` has already been attempted. |
| `none` | No completed batch result within the per-invocation Core budget. The pure runner supplies no final store. |

A stopped batch keeps the effects of its prefix and its last attempted
command. Reissuing the entire batch can duplicate inputs or discard work.
Retry the pending suffix only if repeating its first command is safe.
A provider can have effects before trapping. The Core evaluation budget
is separate from the Forth step budget passed to `run`.

## Guarantees and examples

The [batch theorems](Thms.lean) identify the exact successful prefix,
first nonzero reply and pending suffix. `submitted_exact` transports
batches in both directions through a single-command representation.
`setup_iff` equates finite reply-directed Core sessions with executions
of the bounded client for some uniform budget, assuming a well-typed
starting store and the host-free oracle profile. `setup?_mono` preserves
each completed result as the budget increases.

The [checks](Examples.lean) decode emitted engine bytes and link a
signed two-result provider. They exercise direct and registered calls,
re-entry, pause and drive, stack-limit repair, an absent initializer
and a real provider trap. These are executable examples.

```sh
s=Silmaril.Wasm.Execution.ForthEngine.Source.Session
make check CHECK_TARGETS="+$s.Thms +$s.Examples"
lake env leanchecker --fresh "$s.Thms"
lake env leanchecker --fresh "$s.Examples"
```
