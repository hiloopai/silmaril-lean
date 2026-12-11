# Generated operations of qualified and length-indexed Lem relations

A mode can be meaningful at a fixed dictionary even when the pinned
printer omits the dictionary argument. Consider this entire `probe.lem`.

```lem
class (C 'a) val pick : 'a -> bool end
indreln [R : forall 'a. C 'a => 'a -> 'a -> bool; solve : input -> output -> list]
Step : forall x. pick x ==> R x x
```

At Boolean arguments, let `pick` always return true in one dictionary
and false in another. On the same input `x`, the ordered answers are
respectively `[x]` and `[]`. [Kernel tests][class] derive both from
the original method selector and the existing search program.
`no_common_value` rules out any single dictionary-free implementation.
`incompatible` shows why changing dictionaries also invalidates the
first program's premise agreement.

The [length test][size] certifies the following mode at **every**
natural width. The answer on any Boolean vector is the singleton
containing that vector, including at width zero.

```lem
indreln [R : forall ''n. vector bool ''n -> vector bool ''n -> bool; solve : input -> output -> list]
Step : forall x. true ==> R x x
```

## What the Lem pin accepts

In separate directories run both commands with [Lem at
`3802cb04b53d5f1096a464e51ecbfb2a750a7ccd`][pin]. Set `LEM` to that checkout.

```sh
timeout 90s "$LEM/lem" -lib "$LEM/library" -hol -print_env probe.lem
timeout 90s "$LEM/lem" -lib "$LEM/library" -isa -print_env probe.lem
```

| Input | HOL4 selection | Isabelle selection |
| --- | --- | --- |
| Class mode above | Emits `solve` with a free `dict_Probe_C_a` | Same |
| Append `let fixed = solve true` | Type mismatch between `bool` and rigid `'a` | Same |
| Append a wrapper with the original class prefix | Emits a dictionary parameter on the wrapper but passes only `x` to `solve` | Same |
| Vector mode above | Prints the rigid mode type, then exceeds 90 seconds | Emits the copy with width `_` |
| Remove the vector mode request | Emits the predicate | Emits the predicate |
| Append `let fixed = solve [\| true \|]` to the vector mode | Numeric mismatch between `''n` and `1` | Same |
| Append a wrapper with the original length prefix | Reports “Recursive function with nvars” | Emits the wrapper |

Each wrapper is a `val generic` followed by `let generic x = solve x`.
The class signature is `forall 'a. C 'a => 'a -> list ('a)`.
The length signature is `forall ''n. vector bool ''n -> list (vector bool ''n)`.
With `open import Pervasives` the HOL4 vector mode also printed its
environment and exceeded a six-second bound. A timeout leaves backend
completion undetermined.

For a checker, prepend `open import Maybe` and replace the class mode
suffix beginning with `; solve` by ` witness type tree; check verify;`.
Both selections emit a nullary `tree` storing a free `'a`. Removing
the varying field is possible.

```lem
open import Maybe
class (C 'a) val start : 'a end
indreln [R : forall 'a. C 'a => 'a -> bool witness type tree; check verify;]
Step : forall. true ==> R start
```

Both emit the nullary constructor but `verify` reads a free dictionary.
The [header checker][header] reads the constraints and requests together.
The [descriptor defaults][defaults] leave type parameters, class constraints
and ranges empty for [constructors][ctor], [checkers][checker] and [modes][mode].
These trials ran the Lem front end and printers. They establish no execution
or proof of the emitted code in a native prover.

## Conditional source judgment

Import `Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Thms`.
The namespace is `Reconstruction.Language.Groups.Relations.Rigid` under
`Silmaril.Logic.Lem`. The ordinary `Relations.Requests.plain` and
`.dicts` requirements, whole-file exports and default linker are unchanged.

1. [`Typed`][defs] checks selection, all original scoped operands of
   `Groups.Relations.plan` at every admitted width, and the finite
   presentation at the chosen width. `typed_iff` recovers intrinsic trees.
   `Specializes` compares the complete ordered requests, type parameters,
   predicate and local telescopes, and target of each original rule.
   `Specializes.mode_at` recovers the original name, ordinal and mode.
   Only the schemes in the finite link may change. It uses the same
   scope and rule list. Its lexical world may already specialize methods.
2. `Assignment` fixes an admitted width, the type interpretation and
   all ordered dictionary values. `Presents` compares the entire premise
   and conclusion with the finite rules for every candidate and local
   environment. [`Presents.least`][laws] transfers least closure.
   `public_eq` identifies the original public predicates given their
   `Relations.Means` law. `Ordered` separately checks the typed arguments
   of each recursive call in the actual premise tree. Conjunction alone
   would hide a swap of two calls to the same predicate.
3. `Binding` requires both comparisons for the denotation of the
   supplied scoped trees, a fresh compatible publication and an
   [existing `Program`][prog]. Its proof obligations include total
   search, readiness, argument equality and realized result and witness
   carriers. The supported profiles are witness-free list modes, or
   witnesses and checkers without modes. In the latter case stored
   fields must be independent of both type parameters and widths.
4. `Binding.installed` gives least predicates and the [generated
   equations][meaning] through every extension of the specialized
   installation. `Binding.read` identifies the unique permitted value
   at the resolved key for the same carriers and finite presentation.
   `Use` checks the exact type and size context, assignment, demanded
   type, absence of shadowing and canonical lookup. Internal constructors
   are excluded. The tests cover an alias, ground misuse, changed
   dictionaries and changed widths.

A client needs evidence at each assignment it uses. There is no
automatic synthesis of programs or implicit recovery of a missing
dictionary. Rules for [general monotone predicates](lem-positive-relations.md)
can have infinitary premises. The generated operations here require the
finite linker's decomposition into guards and ordered saturated calls.
The source tests construct list programs. Witness and checker laws here
are conditional on a suitable layout and program.

```sh
m=Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid
lake build --wfail +$m.Tests +$m.SizeTests
lake env leanchecker --fresh $m.Tests
lake env leanchecker --fresh $m.SizeTests
```

[class]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Rigid/Tests.lean
[size]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Rigid/SizeTests.lean
[defs]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Rigid/Defs.lean
[laws]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Rigid/Thms.lean
[prog]: ../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Thms.lean
[meaning]: ../../../Silmaril/Logic/Lem/Indreln/Source/Adapter/Generated/Meaning.lean
[pin]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
[header]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1874-L1901
[defaults]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L134-L151
[ctor]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L1525-L1534
[checker]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L1687-L1698
[mode]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L2055-L2071
