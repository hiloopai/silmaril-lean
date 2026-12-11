# Lem inductive relations with length parameters

A declaration can define a family of predicates. For example, this file
defines a predicate on Boolean vectors at **every** natural length.

```lem
indreln [accept : forall ''n. vector bool ''n -> bool]
  mk : forall v. true ==> accept v
```

At length zero the argument is the empty vector. At each length the
rule forces every vector into the least predicate. Changing the premise
to `false` gives the empty predicate at each of the same lengths.

## Link a named file

Import [`Indreln.Source.Sized.Standard`][standard] under
`Silmaril.Logic.Lem`. Given the certified parse `files` and its
`Standard.prepare` result `p`, use these arguments to the existing
file linker.

```lean
let L := Indreln.Source.Sized.ordinary p.types
let r := Indreln.Source.Sized.rules p L
let h := Indreln.Source.Sized.over p L Indreln.Source.Sized.Unary.supply
Elaboration.linkFilesWith r p.types h files.val
```

The ordinary Standard policy still declines the example. The opt-in
planner precedes the ordinary relation planner and publishes the
original names as numeric families. `owns_standard` proves that
ordinary relation jobs cannot authorize these publications. Use
`reader (owns_standard p L)` for Whole coverage of these installations.
Its ordinary expression reader can be combined with other readers for
mixed files.

The [literal tests][tests] import `Accept` in `client.lem` and declare
`module R = Accept`. For each selection, `matched` proves that this
two-file development has a model, a matching typed source tree and
justified installations under pinned imports. `Shallow.family?`
recovers `Client.R.accept` at its complete profile. `exactValue` proves
its value on **all** inputs for both premises.

To check a third file with a length-polymorphic claim, pass the same
hooks to [`Shallow.Sized.History.Policy.component`][history]. The
`supplement` and `history` definitions in the tests use this route.

```lem
import Client
lemma linked : forall v. Client.R.accept (v : vector bool ''n)
```

`written` identifies the goal with applications of the exported
value. `imported` accounts for every goal of the three-file history.
The goal holds in the induced sorted HOL, HOL4 and Isabelle models
exactly when the written premise is true. At length zero a vector
exists, so the false-premise variant refutes the universal claim.

[`Unary.read?`][unary] recognizes one relation with one rule, one
unannotated binder, a literal Boolean premise and the same binder as
its sole conclusion argument. It checks the actual lexical references,
freshness, type, publication and target. It uses the numeric adapter's
incomplete witness search. The supplier is executable. Installing the
full quantified definition and evaluating an arbitrary higher-order
least predicate are noncomputable here.

## What a family certifies

* [`Headers`][headers] retains the ordinary type slots and the numeric
  slots of each original scheme in order within each kind. The
  `headers` checker requires the same parameter lists and range list
  throughout the group. Members can have different argument types and
  arities. Each result must be Boolean. `admits_iff` identifies the
  domain with **all** written constraints of each member, and
  `specializes` identifies its erased arrows with the predicate type.
* A [`Family`][family] requires a witness of that domain. For each
  assignment it contains the same [open source judgment][open], with
  one tree for the entire premise and one per ordered head argument.
  Member names, binders, annotations, clause labels and head arity are
  checked. Candidates are available as ordinary function values. A
  `Dialect` fixes the source forms and their values in the preceding
  frame at each assignment. A proposed implementation must realize
  them. [`vectors`][vectors] reuses the positional vector rules.
  [`Headers.read?`][read] checks proposed Core clauses using the
  existing source reader. `Family.fromReader` needs a proof of
  success for every admitted assignment.
* [`Admitted M`][family] requires monotonicity of the **entire**
  simultaneous consequence operator for the preceding model `M`, at
  every admitted numeric and ordinary type assignment. There is no
  finiteness or continuity hypothesis. `Family.member` additionally
  requires the ordinary data and list interpretations, realization of
  the source handlers, and satisfaction of their local conditions.
  `Family.isLeast` proves that the predicates satisfy the written
  implications and are contained in every family closed under them.
  These statements are relative to the chosen typing.
* [`Family.check?`][batch] validates the target, publication, promises
  and keys before the [installation][install] runs the compiled terms.
  `Batch.specifies_iff` characterizes the unique table satisfying the
  source law at the designated runtime. Symbols retain the assignment
  even for phantom lengths. [`Evidence.tree_at`][whole] preserves the
  actual tree at each operand position and assignment. Repeated
  expressions remain distinct positions. `Evidence.canonical` and
  `Evidence.preserved` follow the exported keys and the entire runtime
  table through a later extension. `Evidence.input`
  gives the pinned law for `Standard.Denotation.Whole.site_admitted`.
  Varying the earlier primitives requires realization and monotonicity
  at the new model. `Batch.generic_member` characterizes the
  installed abstract model on other carriers with these hypotheses at
  just the size and type assignment being observed.

An inconsistent range list can be well formed. It denotes an empty
set of assignments, so it supplies no predicate instances. Header
formation can preserve it. Family construction and therefore Whole
installation require a populated domain. [`Family.domain`][laws]
gives one named assignment satisfying the original headers together.
The tests prove impossibility for `''n = 0, ''n >= 1` for **any**
dialect, world and rules. Refusal by the witness search alone would
not prove inconsistency.

The general construction supports simultaneous recursion at a common
type and size assignment. It does not provide recursion across
different instantiations, generated witnesses or functions, a complete
expression checker, or automatic
proofs of monotonicity. Supplying types or successful samples at
finitely many lengths cannot fill the remaining instances. Use the
[class-qualified policy](lem-qualified-relations.md) for predicates with
ordinary or length-class requirements.

## Comparisons with HOL

The [common compiler][compile] gives a nonrecursive Core definition
using universal quantification over predicates satisfying the clauses.
Full function spaces contain every characteristic predicate. Function
extensionality recovers the original predicate even if a rule passes it
to another function. `definitions_model` gives the least model under
monotonicity. `definitions_ofRule` agrees with the finite compiler.

In sorted HOL, [`hol_eval_iff`][targets] expands the auxiliary
quantifier to equality with the constantly true function. Its unused
primitive slot can take any value. In the two repository target models,
the parent interprets the preceding symbols, standard data and full
quantification. [`Family.hol4`][sized-targets] reads a fresh ground
definition at each admissible assignment. `isabelle_at` compares the
whole curried value at the same assignment. `isabelle` decodes the
entire extended table. The [input-dependent test][vtest] constructs
original typed trees for `v.[0] ==> leading v`. A written lower bound
provides the index. Both target predicates return the first bit of
every nonempty vector. This test supplies the trees directly.

## Reproduce the checks

```sh
base=Silmaril.Logic.Lem.Indreln
lake build --wfail +$base.Positive.Compile.Tests +$base.Source.Sized.Tests +$base.Source.Sized.VectorTests
for m in Positive.Compile.Tests Source.Sized.Tests Source.Sized.VectorTests
do
  lake env leanchecker --fresh "$base.$m"
done
```

Separately, save the literals from [Tests][tests] and [VectorTests][vtest]
under their given filenames. Keep the two versions of `accept.lem`
in separate directories. With the [pinned Lem compiler][pin], run
`lem -hol -print_env` and `lem -isa -print_env` with the files from
each row in the order shown. Use both versions of `accept.lem` in
the two client trials.

| Source | Both pinned selections | Checked interpretation |
|---|---|---|
| `accept.lem`, true and false variants | Accept, same numeric signature | Opposite results at all lengths |
| `accept.lem client.lem law.lem` | Accept both premises | All target goals hold iff the premise is true |
| `accept.lem fixed.lem` | Reject the assertion with “assertion contains free type variables” | `direct` proves the checked assertion returns the premise |
| `bound.lem` | Accept, print ordinary and numeric parameters | Zero excluded, one admitted |
| `empty.lem` | Accept despite contradictory ranges | No family can be installed |
| `wrong.lem` | Reject unbound `not_v` | Supplier declines |
| `leading.lem` | Accept | First-bit equation at every positive length |

The separate `fixed.lem` contains `assert linked : Accept.accept [|true|]`.
Lean identifies the head of the checked application at length one.
Because it is constant there, its result follows for any argument.
This proof concerns the linked Core claim. Whole coverage in these
tests is for the defining file and its re-export.

For the original `accept.lem` (UTF-8, trailing LF, SHA-256
`e747bbb5198ae151b621b05af130d415a6864eefb5e9f3b447812cc87921acd7`),
HOL4 prints `Hol_reln` without a vector annotation. Isabelle prints
`((bool),_)vector`. The printed environments omit the range lists of
the constrained examples. For the three-file lemma HOL4 emits a
proof placeholder and Isabelle suggests `by auto`, even for the
false-premise variant. The paired replay checks acceptance and
emission only. It establishes neither native theory acceptance nor
preservation of the source index by those printers.

[standard]: ../../../Silmaril/Logic/Lem/Indreln/Source/Sized/Standard.lean
[history]: ../../../Silmaril/Logic/Lem/Shallow/Sized/History/Link.lean
[headers]: ../../../Silmaril/Logic/Lem/Indreln/Source/Sized/Headers.lean
[family]: ../../../Silmaril/Logic/Lem/Indreln/Source/Sized/Defs.lean
[laws]: ../../../Silmaril/Logic/Lem/Indreln/Source/Sized/Thms.lean
[open]: ../../../Silmaril/Logic/Lem/Indreln/Source/Positive/Defs.lean
[read]: ../../../Silmaril/Logic/Lem/Indreln/Source/Sized/Read.lean
[vectors]: ../../../Silmaril/Logic/Lem/Indreln/Source/Sized/Vectors.lean
[batch]: ../../../Silmaril/Logic/Lem/Indreln/Source/Sized/Batch.lean
[install]: ../../../Silmaril/Logic/Lem/Indreln/Source/Sized/Install.lean
[whole]: ../../../Silmaril/Logic/Lem/Indreln/Source/Sized/Whole.lean
[unary]: ../../../Silmaril/Logic/Lem/Indreln/Source/Sized/Unary/Read.lean
[compile]: ../../../Silmaril/Logic/Lem/Indreln/Positive/Compile/Thms.lean
[targets]: ../../../Silmaril/Logic/Lem/Indreln/Positive/Compile/Targets.lean
[sized-targets]: ../../../Silmaril/Logic/Lem/Indreln/Source/Sized/Targets.lean
[tests]: ../../../Silmaril/Logic/Lem/Indreln/Source/Sized/Tests.lean
[vtest]: ../../../Silmaril/Logic/Lem/Indreln/Source/Sized/VectorTests.lean
[pin]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
