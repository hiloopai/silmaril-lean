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

## Whole source files

Import `Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Imports`
for the source and import laws and `Silmaril.Logic.Lem.Reconstruction.Language.Install`
for realization. Use `Header.rigidModes` or `Header.rigidCheckers` with
the same `h.plan` and its scoped terms in an `Installed` node. The
[ordinary export rule][groups] and the default linker are unchanged.

* [`Rigid.Modes h`][modes] is model independent. It requires a
  qualified or sized header, at least one mode, no witness or checker,
  distinct fresh names, decomposable calls, and witness-free list
  requests. Each mode is indexed by its member and written ordinal.
  Supply its symbolic result type and prove the complete site agrees
  with `modeCarrier` at every admitted width. The type parameters,
  ranges and nominal requirements come directly from the group.
  The common order of hidden inputs is the one used by the open
  rules. Public predicates keep their own declared order.
* [`Installed.rigidModes_iff`][installed] extracts the model law
  for the exact trees in the file. [`Modes.Means`][realization]
  requires least public predicates and an ordered finite presentation
  shared by **all** modes at each assignment. The modes must satisfy
  the existing [complete search law][meaning], including eventual
  stability, order and multiplicity. [`Modes.sound`][sound] derives
  these laws from `Modes.Realized` by matching the public tables to
  admitted programs. This requires `Presents` and `Ordered` at
  every point. Values alone cannot certify the recursive occurrences.
* [`Qualified.Form.rigid`][calls] reads the marked indexed symbol
  under the original parameter names and width environment. It checks
  resolution and shadowing, then takes each hidden input from its
  nearest typed lexical binding. The ordinary family call is blocked
  for that canonical key. [`Modes.retained`][imports] proves that
  subsequent typed jobs preserve the signature and this restriction.
  Start with `m.saved p B` at publication and use `.trace` and
  `.chain` for modeled continuations. [`Means.read`][sound] then
  recovers the **unique** assignment, the value at that assignment
  and its original search law. No fresh instance search is involved.

The [class file][classfile] proves a model for both selections, all
type interpretations and all dictionaries. An alias reads the two
different Boolean answers above. A missing or changed dictionary
fails. The [vector development][sizefile] proves exact erasure and
a model of the two files at every width. Its second file is

```lem
import Probe
val generic : forall ''n. vector bool ''n -> list (vector bool ''n)
let generic = Probe.solve
```

Adding `client.lem` after `probe.lem` in the pin commands above
prints the signature under both selections. Isabelle emits the alias.
HOL4 reports “Recursive function with nvars” on the last line.
The kernel tests prove the singleton result in the **source model**.
The explicit hidden-input convention is a conditional interpretation
of the ambiguous class mode. It gives no correctness guarantee for
the free dictionary in the printed code.

### Fixed witnesses and checkers

[`Rigid.Checkers h`][checkers] requires a witness and a checker on
every member, distinct fresh names and no search modes. The qualified
or sized prefix governs the predicates and checkers. Each rule gives
one **closed** constructor scheme, with fields in binder order followed
by one child per predicate call in the original premise. `stable` checks
the same shape at every width. `fixed` checks that replacing the type
parameters and weakening the fields back recovers every original field.
[`ctor_at`][operations] proves this for the entire constructor type.
`no_parameter` and `same_fields` rule out a stored free parameter and
a field whose type changes with the width. The imported head must be
`Maybe.maybe`, with the ordinary `Maybe.Nothing` and `Maybe.Just`
signatures. None of these typing conditions requires a model.

[`Installed.rigidCheckers_iff`][installed] recovers the law for the
file's own operand trees. At every assignment [`Checkers.Means`][realization]
requires a finite presentation of the original rules and calls, the
same shape and the existing [constructor and checker equations][meaning].
All constructors refer to the same closed public values at every
assignment. `MaybeHeader.Agrees` pins the result encoding to the
preceding model of both optional constructors at every payload type.
[`Checkers.sound`][sound] discharges these obligations from a family
of programs. With no modes, `Program.checkers` needs a full quantifier
and realized carriers. Checking recurses on the supplied finite tree
and compares the required argument tuple of each child.

[`Checkers.Means.complete`][sound] characterizes membership in each
published predicate by the existence of a witness whose checker returns
the given tuple. [`Operation`][operations] shares the rigid lookup,
unique assignment and [import laws][imports] with list modes. Apply
`Checkers.Means.read` to the saved checker after any modeled suffix.
`Checkers.ctor_read` identifies the closed constructor in a retaining
client regardless of the client's type environment.

The [kernel example][checkerfile] uses the entire four-line `R start`
file above and a preceding `Maybe` interface interpreted by Lean
`Option`. It proves exact erasure, typing and a model on both selections.
There is exactly one witness, so its carrier is equivalent to `Unit`.
Reading `Alias.verify Alias.Step_witness` returns `Just start` at every
carrier and dictionary. Two Boolean dictionaries give different results
on that same witness. The test rejects a missing or substituted
dictionary. It supplies the imported interface directly and does not
replay the whole Maybe library. These source equations give no native
correctness claim for the free dictionary printed by either backend.

## Conditional judgment at one assignment

Import `Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Thms`.
The namespace is `Reconstruction.Language.Groups.Relations.Rigid` under
`Silmaril.Logic.Lem`. The ordinary `Relations.Requests.plain` and
`.dicts` requirements remain local to `Exports.generated`.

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
The two whole-file rules cover separate profiles. Combining search
with a parameterized witness or omitting some checker requests is
outside those rules.

```sh
m=Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid
lake build --wfail +$m.ClassFileTests +$m.SizeFileTests +$m.CheckerTests
lake env leanchecker --fresh $m.ClassFileTests
lake env leanchecker --fresh $m.SizeFileTests
lake env leanchecker --fresh $m.CheckerTests
```

[groups]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups.lean
[checkers]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Rigid/Checkers.lean
[operations]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Rigid/Operation.lean
[checkerfile]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Rigid/CheckerTests.lean
[modes]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Rigid/Modes.lean
[installed]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Meaning.lean
[realization]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Rigid/Realization.lean
[sound]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Rigid/Soundness.lean
[calls]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Qualified/Calls.lean
[imports]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Rigid/Imports.lean
[classfile]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Rigid/ClassFileTests.lean
[sizefile]: ../../../Silmaril/Logic/Lem/Reconstruction/Language/Groups/Rigid/SizeFileTests.lean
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
