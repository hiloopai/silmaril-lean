# Pinned SQLite Lemon grammar-to-source acceptance

Import `Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.GrammarSource.Thms`.
`Profile.source_accepted_iff_grammar_derivation` applies to both the default
and extended profiles of
[SQLite `1e4e45df`](https://github.com/sqlite/sqlite/tree/1e4e45df2465b56feeccc75f413be502768f95a9).
For a supplied positive fixed stack capacity, a fuel budget per call, a
complete token list, an EOF payload, and a syntax trace, it equates:

- Clean acceptance at explicit EOF by the source-loop model over the decoded
  emitted table. The source witnesses keep the exact reports for every call
  and the concatenated ordered events.
- A `Stream` derivation under the checked policy of the normalized input,
  using the same stack capacity and no more than the supplied fuel on any
  call. The derivation gives an occurrence-labeled syntax tree whose ordered
  token yield is the original list, including token names and payloads.

[Public theorem](../../../Silmaril/Formats/Sqlite/Grammar/Lemon/Emitted/GrammarSource/Thms.lean) ·
[Source-loop contract](sqlite-lemon-source-loop.md)

The derivation carries a `ReplayLineage` for its input. It identifies the
active grammar denoted by the pinned `parse.y` chunks, the exact reachable
LR(0) graph, nullable and FIRST facts, exact propagated lookaheads, and the
ordered action survivors. The complete normalization image targets the
same input after a checked permutation of row indices and shift targets.
The lineage checks the discovery order, the resorting and exact
auto-reduction suffix. The retained logical state sequence equals the
captured C index-to-logical-ID array, and the symbol order equals the
emitted snapshot order. Packed C array decoding has its own certificate.
The derivation uses `input.policy profile.grammar` and the proof rewrites
`ReplayLineage.input_eq` to identify this input with the one used in emitted
query replay. [Source grammar](sqlite-lemon-source.md) ·
[Ordered actions](sqlite-lemon-actions.md) ·
[Normalization](lemon-logical-normalization.md) ·
[Emitted query bridge](sqlite-lemon-emitted-bridge.md)

## Model and provenance boundaries

- Lean checks reading and elaboration of the embedded `parse.y` chunks. The
  reproduction script compares them with the SHA-256-pinned public source
  bytes. The embedded C-table definitions come from a reproducible capture
  of generated `parse.c` arrays and macros. The pinned native generator,
  its identity probe, the Python extractor, and byte comparisons establish
  that provenance. Lean checks decoding, rule shapes, and abstract table
  agreement over the committed data. Complete native export regeneration
  checks correspondence with Lemon's `FindActions` and generation passes.
  [Ordered action regeneration](sqlite-lemon-actions.md) ·
  [Emitted data](sqlite-lemon-emitted-control.md)
- `SourceLoop` models the control of the pinned `lempar.c` template with no
  error recovery and an abstract fixed-capacity stack, including its
  sentinel. The model uses decoded decisions, gotos, and abstract hooks.
  Fuel bounds the number of loop decisions per call. Exhaustion is a
  distinct outcome, so absence of acceptance at one bound does not imply
  syntax rejection. Native integer and pointer execution, allocation and
  growable stacks, SQLite's tokenizer and driver, and C actions and
  destructors are outside the theorem. [Template abstraction](sqlite-lemon-source-loop.md#common-boundary)
- The tree represents grammar occurrences, including code-free unary
  occurrences restored from checked goto folds. The ordered abstract
  callback trace follows the normalized loop, including original
  lookahead payloads. SQLite's C semantic values and post-parse ASTs
  are outside the result. The `Stream` side describes the committed
  Lemon policy at the supplied bounds. Unrestricted CFG recognition
  is outside its scope. [Derivations and observations](sqlite-lemon.md#certified-grammar-derivations)

## Reproduce and audit

From the repository root, use the pinned Lean toolchain and the public
build prerequisites listed in the [SQLite Lemon guide](sqlite-lemon.md#quick-start-and-checks).

```sh
make sqlite-lemon-check
bash tools/sqlite-lemon/normalized-input.sh --check-order
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.GrammarSource.Thms

open Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted (Profile)

#check Profile.default.source_accepted_iff_grammar_derivation
#check Profile.extended.source_accepted_iff_grammar_derivation
#print axioms Profile.replay_lineage
#print axioms Profile.source_accepted_iff_grammar_derivation
LEAN
```

The build replays the kernel certificates for both profiles. The native
checks regenerate the pinned inputs, compare them with the committed
artifacts, and exercise the parser control fixtures. The axiom audit permits
only `propext`, `Classical.choice`, and `Quot.sound`.
