# Compiling a checked Lem development

For any checked file or linked batch, the three mathematical translations
preserve and reflect truth in the designated interpretation and consequence
over the chosen admissible models. All ordinary defining equations hold in
the designated interpretation. Claims remain to be proved and can be false.

Start with [`Development.Target`](../../../Silmaril/Logic/Lem/Development/Targets/Equations/Instances.lean).
Pass an [`Elaboration.Build`](../../../Silmaril/Logic/Lem/Elaboration/File/Defs.lean),
such as `d.development` from a successful [`Standard.linkSources` or `linkFiles`](lem-standard.md).
For a stock backend comparison, select `.hol` or `.isabelle` **before linking**.
Imports, filtered declarations and interpretations may differ. Applying two
compilers to one build compares two mathematical images of the same development.
[Cross-target agreement](lem-cross-target.md) concerns two distinct links.

| Executable function | Content of one output row | Interpretation |
| --- | --- | --- |
| `compileHOL b` | [Deep HOL sequent](lem-targets.md), signature layout and binding | Standard HOL model, with a shallow Lean reading |
| `compileHOL4 b` | [Typed HOL4 sentence](logic-hol4.md#composing-the-lem-and-hol4-institutions), qualified signature and binding | HOL4 model at each assignment, also reducible to sorted HOL |
| `compileIsabelle b` | [Closed Pure judgment](lem-isabelle.md) with its HOL signature and view | Isabelle/HOL expansion of the standard model |

The [compiler](../../../Silmaril/Logic/Lem/Development/Targets/Equations/Defs.lean)
returns two ordered lists. `equations` pairs canonical keys with equalities
between freshly defined globals and their original bodies. Both sides are
relinked into the final fragment before allocating slots. `goals` pairs
claim jobs with translated sentences, retaining labels, scope and source.
`Build.claimed` and `Build.obligation_origin` connect those jobs to active
source declarations in both directions. `goals_jobs` gives exact list
equality, including schemas absent from `Build.claims`.
`EquationCompiler.definition_mem` gives the checked lowering, scheme admission,
final lookup and literal output row for each ordinary definition job.
[`VerifiedTargets.definition_job`](../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Sites.lean)
gives its law in the source presentation. An installer may introduce further
ordinary definitions. A new primitive batch is handled by its own policy.

## Link two files and prove the translated claims

```lean
module
import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
meta import Silmaril.Logic.Lem.Shallow.Standard

open Silmaril.Logic Silmaril.Logic.Lem Development
open scoped Shallow

private def files := lem_files% [
  "b.lem" => "import A
let accept x = A.keep x
lemma every : forall y. accept y
assert ground : accept true",
  "a.lem" => "let keep x = true"]
private def d := lem_standard% files .hol
private abbrev b := d.development
private def out := Target.compileHOL4 b

#guard out.equations.map Prod.fst == [["A", "keep"], ["B", "accept"]]
#guard out.goals.map (fun row => row.2.params) == [1, 0]

private def every := Shallow.namedObligation b ["B", "every"] (by decide +kernel)
private def ground := Shallow.namedObligation b ["B", "ground"] (by decide +kernel)

example : ∀ row ∈ out.goals, HOL4.FromLem.Family.family.holds (runtime b.world) row.2 := by
  apply (Target.compileHOL4_correct b HOL4.FromLem.Family.generated).2.mpr
  have allGoals : b.obligations = [every.claim, ground.claim] := by lem_rfl
  intro q h
  rw [allGoals, List.mem_cons, List.mem_singleton] at h
  rcases h with rfl | rfl <;> intro δ ρ <;> lem_rfl
```

The first projection of `compileHOL4_correct` discharges both definitions.
Its second projection transfers the proof at the original declaration sites.
The [regression](../../../Silmaril/Logic/Lem/Development/Targets/Equations/Tests.lean)
checks both Standard profiles and removes the equation for `B.accept`.
A model keeps the primitive inputs and `A.keep` unchanged. It interprets
`B.accept` as false on singleton carriers and true on all other carriers.
It passes `accept true` at `Bool` but refutes `every` at `Unit`. This
countermodel expands through each target comorphism. Ground testing alone
would miss the error.

## Read the internal HOL output in Lean

Each compiler has an `_eq` theorem identifying its two lists with those
of the institutional translation, and a `_correct` theorem at the runtime.
The latter takes no hypotheses about the truth of claims or agreement of
defined symbols. For the internal target, `holds_shallow_iff` applies to
either list.

```lean
module
import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
open Silmaril.Logic.Lem Development

example {t reg w fs} (b : Elaboration.Build t reg w fs) :
    ∀ row ∈ (Target.compileHOL b).equations, ∀ δ,
      row.2.sentence.shallow (row.2.binding.model (runtime b.world).terms δ) :=
  fun row h => (Target.holds_shallow_iff _ _).mp ((Target.compileHOL_correct b).1 row h)
```

The same interpretation supplies all components. A component has its own
slots and is evaluated at **every** assignment of pointed small Lean types,
including parameters absent from the result type. Satisfaction ranges over
all local environments. [`ToHOL.checked_denote`](../../../Silmaril/Logic/Lem/ToHOL/Thms.lean)
also relates open terms of arbitrary result type to the shallow value at
each valuation. HOL type valuations alone would lose the distinguished
points. Components can reuse slot numbers for different symbols, so keep
the bindings. Concatenating bare formulas in one native signature can
change their meaning.

## Vary the imports or continue a build

Use the [general theorems](../../../Silmaril/Logic/Lem/Development/Targets/Equations/Thms.lean)
with `E = Target.hol`, `Target.hol4 V` or `Target.isabelle`.
Here `e = b.files.extension`, `C` is the starting contract and `P` is a
policy assigning a contract to each primitive installation. The underlying
Core comorphism is `c`. For an ambient target model `X`, form its reduct
`M = c.mod _ X` and the [input table](lem-verified-targets.md)
`I = M.reduct (includeImports e)`. The table contains the nominal type
model, all starting symbols and all fresh primitives at their full schemes.

1. `E.solves_iff` says the defining equations hold exactly when `restore e I = M`.
   Reconstruction evaluates the linked bodies using only `I`.
   `E.runtime_iff` thus tests runtime agreement using the input table and
   equations alone. `E.runtime_goals_at` transfers all goals for **any**
   model passing this test. `E.runtime_exists` supplies a realization
   independently of the goals.
2. For an open contract, `E.admitted_iff` requires the equations and
   `permitted P e C I`. The latter checks the starting contract and each
   installation on its intermediate reduct of the reconstruction.
   `E.expands_iff` says this test is necessary and sufficient for an
   admitted expansion of the table. An inconsistent policy can admit
   nothing. Use a witness or [coverage of the imports](lem-development.md)
   before claiming consistency or conservativity.
3. `E.entails_iff` compares consequence in `linked b P C` with truth of
   the translated conclusion in every ambient model solving the equations,
   passing the input test and satisfying **all** translated premises.
   `E.reduct_iff` and `E.solves_append` allow separate compilation of
   compatible batches. Test the prefix on the target reduct and the suffix
   on the same final model. A suffix installation may restrict the old models.

The three comorphisms already prove the model expansion used in steps 1–3.
For another target, give an existing Core comorphism an equality translation
and prove its satisfaction law for open, typed operands. `EquationCompiler.post`
carries this law through a further comorphism. `Target.lower` gives the
[development institution map](lem-development.md#targets-and-proof-assumptions).
Model expansion is needed for the general reflection and existence results.
The regression also composes through HOL4's sorted kernel and through the
internal HOL to Isabelle/HOL map.

## What still needs a proof

* [Numeric families](lem-numeric.md) range over all natural-number assignments
  satisfying the written ranges. Specialize first, retaining the canonical
  symbol even if two assignments erase to the same type. `Linked.numeric`
  uses a plain-value installation publishing a family. `Linked.specialize_source`
  handles unqualified signatures and `Linked.qualifiedNumeric` handles
  dictionary arrows. `Embedding.family_value` commutes with reduct at every
  admitted size and pointed type assignment. The finite equation list does
  not enumerate an infinite family or bind length variables in stock HOL.
* [Class constraints](lem-classes.md) elaborate to explicit evidence.
  Open dictionary arguments range over their carriers. To identify a
  particular method, prove that the selected dictionary supplies it.
  `E.residual_equation_iff` reduces any further typed equality, including
  an inline replacement, to equality on primitive inputs at **all** type
  assignments and locals once the model solves the history.
* [Data and patterns](lem-patterns.md) need the appropriate constructor,
  observer and first-match laws. A total default on a miss only describes
  the chosen completion. [Recursion](lem-recursion.md) needs a least-solution
  or termination argument to justify the intended source behavior.
  `recursive_expansion` requires totality at every assignment.
  The designated runtime supplies installed values. A broader policy must
  validate the relevant source laws on the other admitted tables.
* For extra target axioms `A`, `E.cover_inputs_iff` gives the exact
  expansion hypothesis of `Target.borrow`. For **each** permitted input
  satisfying the reduced premises, exhibit **one** target model realizing
  that table, all defining equations and all of `A`. This test never
  assumes the conclusion. The [joint model criteria](lem-emitted.md#joint-models-and-signature-reducts)
  check shared ground operations and carrier compatibility for native batches.

The guarantee covers checked Core lowerings. [Source admission and adapter
coverage](lem-coverage.md), library meanings, foreign directives, stock
printer output and prover kernels have separate obligations. For actual
emitted declarations use the [artifact validators](lem-emitted.md).
An induced family need not be representable in one stock polymorphic
signature. These results give no completeness theorem for Lem elaboration
or for native provability.

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Lem.Development.Targets.Equations.Tests"
```
