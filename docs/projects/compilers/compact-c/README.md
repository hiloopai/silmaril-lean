# Compact C

Compact C models a few typed C fragments in small, independently versioned
S-expression formats. It preserves links to exact typed Ail and Core where
checked; it is not a replacement C parser or a complete interpretation of C.

## Quickstart

Browse the committed artifacts from the repository root with Python and Make.

```sh
make compiler-explorer-serve
```

The server stays in its terminal until Ctrl-C. Open
[the local compiler explorer](http://127.0.0.1:8765/) and choose **Compact C examples**.
Use **Exact text** to switch from formatted S-expressions and **Exact bytes**
to download the content-addressed artifact. The URL records the example and
both pane selections. The padded-struct example has separate C, typed Ail,
Core, compact tree and origins views. The field-cast example also has a
scalar continuation and a seeded results table.

A fresh local database shows the layout projection and elaboration as unchecked.
A reused database can retain evidence for an exact matching manifest. The
current published explorer uses public project records and shows layout as unchecked
because it has no layout binding record.

### Check the prototype and load local evidence

With the pinned Lean toolchain, run the following from the same checkout.
The first build may need to compile or restore the imported Lean closure.

```sh
make compact-c-check
make compiler-explorer-check
make compiler-explorer-serve
```

The focused check builds with warnings as errors, runs the exact fixtures,
prints a 12-declaration axiom inventory for review and replays the selected
modules. The inventory is informational. The full explorer check enforces
its proof axiom allowlist in the exporter and populates the default database
with local evidence. These commands need no Docker.

Look for `add3 = 6`, scalar narrowing `257 → 1` and the padded member `37`.
The joint field-cast table shows `-1 → 255` and `300 → 44` in compact, projected
Flow, C2 and corrected Core. The template prints `40` and `2` for two fills
on entry `20`, plus an early return of `9` on entry `0`.

A **verified** stage binds the exact artifact renderings to a kernel-checked
projection or elaboration equality. The **evaluated** typed Ail stage reports
a compiled frontend check. The scalar, template and joint panes are neutral
comparisons. See the [evidence matrix](capabilities.md) for the scope of each.

With `playwright-core` and Chromium installed, check the verified local views
and save screenshots with:

```sh
node tools/compiler-explorer/tests/compact_browser.mjs \
  http://127.0.0.1:8765/ "$(git rev-parse HEAD)" /tmp/compact-c-browser
```

## Entry points

- Import [`Silmaril.Compiler.C.Compact.Toolkit.Defs`](../../../../Silmaril/Compiler/C/Compact/Toolkit/Defs.lean)
  for the public codecs and runtime interfaces. Each dialect keeps its own
  syntax and wire tag; the original signed-int bytes and imports are unchanged.
- Start with the [capability and proof matrix](capabilities.md), then read
  [scalars](scalars.md), [layout and pointers](layout.md),
  [the joint field cast](layout-scalar.md), or [kinded templates](templates.md).
  The [signed-int explorer guide](../../compiler-explorer.md#compact-signed-int-view)
  documents the original wire, source origins and size study.
- The [architecture](architecture.md) explains the Flow/C0/C2/Core boundary and
  why recognition, elaboration and execution are different claims.
