# Compact C

The aim is to make useful fragments of typed C small enough to inspect without
discarding their connection to exact Ail and Core artifacts. The
[explorer guide](../compiler-explorer.md#compact-signed-int-view) documents the
signed-int wire format, provenance, and measurements. This directory documents
the [shared interface](architecture.md) and [next milestones](workstreams.md).

The first fragment covers nonnegative signed-int literals, initialized slot
reads, checked addition, signed comparison, initialized locals, branches
and returns. Its Ail recognizer refuses unsupported syntax. The new shared flow
layer proves agreement with the existing compact evaluator without changing
recognition, serialized bytes, origins, or evidence bindings. It does not add
new accepted C constructs.

## Verify

From the repository root:

```sh
lake build --wfail Silmaril.Compiler.C.Compact.Flow.Examples
for module in Silmaril.Proofs.Compiler.C.Flow Silmaril.Compiler.C.Flow.Thms \
    Silmaril.Proofs.Compiler.C.CompactFlow Silmaril.Compiler.C.Compact.Flow.Thms \
    Silmaril.Compiler.C.Compact.Flow.Examples; do
  lake env leanchecker "$module" || exit
done
```

The executable codec regressions run both arms of a decoded signed-int body.
Kernel-reduced tests check the exact signed-overflow stop, declaration order,
fallthrough and early return. Replay rechecks the named modules over stored imports, not the entire
transitive closure. Use `make compiler-explorer-check` for the existing full
artifact/status/UI-unit regression; the flow layer does not change the wire.
