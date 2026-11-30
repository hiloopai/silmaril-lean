# Compact C

Compact C models a few typed C fragments in small, independently versioned
S-expression formats. It preserves links to exact typed Ail and Core where
checked; it is not a replacement C parser or a complete interpretation of C.

## Quickstart

From the repository root with the pinned Lean toolchain. A first build may
need to build or restore the imported Lean closure.

```sh
make compact-c-check
```

This builds the prototype with warnings as errors, decodes and runs the exact
signed-int, scalar, padded struct, field-cast and template fixtures, runs
the Ail/Core harnesses, audits axioms and replays the selected proof modules.
The check needs no Docker and replays the selected modules.

Look for `add3 = 6`, scalar narrowing `257 → 1`, and the padded member `37`.
The field-cast table shows `-1 → 255` and `300 → 44` in the compact, projected
Flow, C2 and corrected Core runs.
The template prints `40` for its copy filling on `20`, `2` for the test filling
on `20`, and an early return of `9` on `0`.

To inspect the artifacts in a browser:

```sh
make compiler-explorer-check
make compiler-explorer-serve
```

`make compiler-explorer-serve` stays running in its terminal. Open
[the local compiler explorer](http://127.0.0.1:8765/) and use **Compact C examples**.
Select **Exact text** to leave the formatted display, or
**Exact bytes** to download the content-addressed artifact. For the padded
struct, switch the source between C, typed Ail and Core and the target between
the compact tree and its origin table. For the field-cast example, switch the
target between the compact member read, scalar continuation, origins and seeded
results. A verified stage means the exporter matched that stage's theorem and
exact renderings. The scope of each check is in the [evidence matrix](capabilities.md).
Scalar, template and field-cast panes show neutral comparisons. Serving without
the preceding check also leaves the proof-bearing cases unchecked.

With `playwright-core` and Chromium installed, check the served views and capture
screenshots with:

```sh
node tools/compiler-explorer/tests/compact_browser.mjs \
  http://127.0.0.1:8765/ "$(git rev-parse HEAD)" /tmp/compact-c-browser
```

## Entry points

- Import [`Silmaril.Compiler.C.Compact.Toolkit.Defs`](../../../Silmaril/Compiler/C/Compact/Toolkit/Defs.lean)
  for the public codecs and runtime interfaces. Each dialect keeps its own
  syntax and wire tag; the original signed-int bytes and imports are unchanged.
- Start with the [capability and proof matrix](capabilities.md), then read
  [scalars](scalars.md), [layout and pointers](layout.md),
  [the joint field cast](layout-scalar.md), or [kinded templates](templates.md).
  The [signed-int explorer guide](../compiler-explorer.md#compact-signed-int-view)
  documents the original wire, source origins and size study.
- The [architecture](architecture.md) explains the Flow/C0/C2/Core boundary and
  why recognition, elaboration and execution are different claims.
