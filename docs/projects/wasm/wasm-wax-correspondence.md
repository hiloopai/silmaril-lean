# WAX correspondence with Core 3.0

[Correspondence](../../../Silmaril/Wasm/Wax/Full/Correspondence) specifies
proof obligations for [WAX v0.3.0](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047).
There is no full instance. The following regression explains one obstacle.

```wax
tag e(i32);
fn f() {}
```

`tagObstruction` proves that the ordinary front end and validated AST
projection succeed with a declaratively valid Core module. Plain WAT
reads back to a different module. The [type-order regression](../../../Silmaril/Wasm/Wax/Full/Compile/PlainReadback/TypeOrder/Examples/Thms.lean)
assigns the tag and function indices 0,1 in text and 1,0 in the resolver.
Production decompilation rejects the projected module because of the tag.
`noFullReverse` rules out an exact production inverse for **any** forward
contract whose envelope includes this source. Revisit this leaf theorem
when conversion gains tag support. No runtime or default changes are needed
to state the obstruction.

## Obligations

* `Grammar` requires lexical spans, tokens, whole-input
  [productions and semantic actions](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/parser.mly)
  and ordered `-D` specialization. `Front` relates these to string and
  strict UTF-8 entries. `Rules` separates well-formedness, closure, feature
  eligibility, typing, WAX guards, permissible derivations and static choice.
  Include ill-typed forms in the full envelope. Specify magnitude and context
  before defaulting widths, definite initialization, shadowing, stepped
  continues, operand order and implicit index allocation.
* Supply these judgments by **independent rules**. A field of predicate type
  cannot guarantee independence. Defining them by successful production
  execution or fixed points would invalidate a coverage claim.
  `Projects` is explicitly the implementation graph under test.
  `Forward` requires admission iff a selected derivation exists, projection
  of every in-scope successful output, agreement both ways and Core validity.
  `positive` restricts scope to admitted witnesses and gives no rejection
  result for other sources.
* Start with default features and the closed
  [Core bridge profile](../../../Silmaril/Wasm/Wax/Full/Compile/Bridge/Domain/Defs.lean).
  Include Core GC, exceptions and SIMD. Exclude threads, stack switching,
  custom descriptors, custom pages, wide arithmetic, legacy exceptions and
  compact import encoding. Check module attributes too. Open guards require
  a separate `Residual` contract for configuration and owner selection,
  resource bounds, extended WAT and rejection by plain and binary outputs.
* `Meaning` requires independent WAX execution rules. Compare sets of
  startup and shared-store export-call traces under common numerical profile,
  host, initial store and imports. Include traps, exceptions, divergence,
  growth and nondeterministic choices. Prove simulation in both directions
  before using `observations_iff`. The trace model does not expose every
  final store. Neither validation nor equality of two backend projections
  supplies WAX semantics.

## Composition

| Boundary | Laws and limits |
| --- | --- |
| AST | Given `Forward`, `image_iff` characterizes successful projection in scope. `Reverse` requires exact acceptance of that independent image and recompilation to the input. `normalizes_idem` and `kernel_iff_normal` give canonical source representatives. Injection modulo an independently specified equivalence additionally requires `KernelExact`. |
| Source text | `Printable` and `text_section` require re-entry under the same options through string and UTF-8, with the same Core and equivalent AST. Original comments, locations and sugar can be lost. |
| WAT | `WatLaws` and `wat_iff` use `Wasm.Wat.Encodes`, a selected reading and canonical print/read. Exact plain readback requires aligned schedules. Renaming all type uses, validity and trace preservation are separate obligations. |
| Wasm bytes | `BinaryLaws` requires independent `Binary.Core.Encodes` witnesses for production and canonical writers. `bytes_iff` lifts an exact Core inverse to arbitrary grammar encodings with at most 50,000 declared locals per function. Bound indices and vector, local-run, body, section and UTF-8 name lengths separately. Each writer needs its own size estimates. |
| Metadata | The Core decoder discards custom sections. `Lossless` is a separate complete-output obligation covering layout, names, hints and encoding choices. Raw input bytes may require a sidecar. |

Exact typed erasure must preserve the ordered export list. The supported
[export normalization](../../../Silmaril/Wasm/Wax/Full/Decompile/ExportNormalize/Thms.lean)
preserves each target's name order and permutes covered targets under
index bounds. Unique-name lookup alone gives no theorem about enumeration,
module observations or equality of normalized modules. Binary canonicalization
retains export order. Even stripped writers can differ for the same Core
because signed and unsigned LEB128 spell index 64 differently.
[Canonical equality](../../../Silmaril/Wasm/Binary/Core/Canonical/Thms.lean)
compares successful canonical encodings. No quotient by export permutation
or by observational equivalence is claimed.

Build all declarations with the repository toolchain using
`lake build --wfail +Silmaril.Wasm.Wax.Full.Correspondence.Obstruction.Thms`.
