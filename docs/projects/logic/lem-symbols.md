# Comparing symbols in a linked Lem world

Use `Directives.Linker.compareBodiesWith w.symbolEq` to check two typed
bodies over one world. [The verifier][verifier] takes one beta reduction
pass and compares the resulting syntax, including the scheme, symbol
and every type argument of each global reference. A successful result
carries equality of the two original bodies' values in every model.
A failure can mean that an opaque symbol declined comparison.

```lean
module
import Silmaril.Logic.Lem.Elaboration.World.Thms
import Silmaril.Logic.Lem.Directives.Linker.Agreement

open Silmaril.Logic.Lem
open Core Elaboration

private def w := World.start {target := .hol} Core.TypeModel.unit

private def body (k : Nat) : Body w.frag ⟨0, .nat⟩ :=
  (Data.numeral k).map w.data

example : (Directives.Linker.compareBodiesWith w.symbolEq
    (body 7) (.app (.lam (.var 0)) (body 7))).isSome := by decide +kernel

example : (Directives.Linker.compareBodiesWith w.symbolEq
    (body 7) (body 8)).isNone := by decide +kernel
```

## Supply a comparator

[`Core.Fragment.SymbolEq`][symbols] takes two constants at the same
scheme and returns an optional Lean proof of their equality. Use
`Fragment.SymbolEq.ofDecidable` when the constructor family has
decidable equality. A partial comparator may decline even when passed
the same symbol twice.

- A policy with model `M` and comparator `cmp` can set
  `basis := Basis.onWith M cmp`. Its reference and `Basis.onSelf M`
  inclusion are unchanged. `Basis.on M` leaves comparison opaque.
- A primitive installation can set `Primitives.symbolEq`. A plain
  `World.extend` compares its own fresh symbol automatically.
- [`World.intrinsic_symbolEq`][world] covers data and list intrinsics.
  `World.start_symbolEq` and `World.install_symbolEq` recover the
  supplied comparisons. `Extension.symbolEq` preserves success and
  refusal under any chain of extensions.

The [pattern][pattern] and [higher-expression][sugar] policies supply
comparison for pattern tests and set operations. The logical Sugar
policy also compares the symbol for [full quantification][quantifier].
This check does not evaluate a predicate or decide equality of values
at arbitrary types.

The [scalar comparator][scalar] matches unit, bit, byte, string and
numeral literals, character codes, external operation tags and the
failure symbol. `Scalar.symbolEq_iff` characterizes success exactly
at each scheme. For example, conversion to `nat` and conversion to
`Num.natural` both return Lean natural numbers. Their tags are distinct.
A Lem numeral carries a `Scalar.numeral` payload and a separate
[conversion selected by the class system][numeral]. The check cannot
infer that two conversions agree from their payloads.

The [library adapter][adapter] supplies this comparator only on its
scalar summand. The carrier restriction and the arithmetic observations
are unchanged. The adapter's Boolean summand remains opaque.

## Which identity matters?

Union tags distinguish copies of a primitive. For example, Pattern and
Sugar each have an empty-list test. Both copies are comparable within
their own component. A proposed replacement must use the inclusion
from the component that supplied the original symbol. Different source
aliases can name the same underlying constant. Different constants can
have equal designated values.

Comparing symbols within each of two [prover selections][joint] cannot
establish that their interpretations agree. A shared typed fragment
and agreement on the relevant primitives can justify that extra step.
The [directive rules][directives] govern whether a replacement is
allowed at the source site.

## Run the regressions

```sh
lake build --wfail +Silmaril.Logic.Lem.Elaboration.World.Tests +Silmaril.Logic.Lem.Elaboration.World.BasisTests
lake build --wfail +Silmaril.Logic.Lem.Library.Scalar.SymbolTests
```

The [world tests][tests] distinguish intrinsic, supplied and opaque
copies of list cons. The [basis tests][basis-tests] compare a saved
pattern body after a Standard import on both selections. They also
distinguish empty from nonempty, the two copies of the empty test and
different instantiations of the logical quantifier.

[scalar]: ../../../Silmaril/Logic/Lem/Library/Scalar/Symbols.lean
[numeral]: ../../../Silmaril/Logic/Lem/Classes/Adapter/Numerals.lean
[adapter]: ../../../Silmaril/Logic/Lem/Library/Adapter/Defs.lean
[symbols]: ../../../Silmaril/Logic/Lem/Core/Library/Symbols.lean
[world]: ../../../Silmaril/Logic/Lem/Elaboration/World/Thms.lean
[verifier]: ../../../Silmaril/Logic/Lem/Directives/Linker/Thms.lean
[pattern]: ../../../Silmaril/Logic/Lem/Pattern/Linker/Defs.lean
[sugar]: ../../../Silmaril/Logic/Lem/Sugar/Adapter/Standard.lean
[quantifier]: ../../../Silmaril/Logic/Lem/Indreln/Compile/Symbols.lean
[tests]: ../../../Silmaril/Logic/Lem/Elaboration/World/Tests.lean
[basis-tests]: ../../../Silmaril/Logic/Lem/Elaboration/World/BasisTests.lean
[joint]: lem-cross-target.md
[directives]: lem-directives.md
