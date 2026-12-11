# HOL in Lean

[`Silmaril.Logic.HOLLight`](../../Silmaril/Logic/HOLLight.lean) supplies
a sequent calculus and standard models in Lean. A checked term denotes a Lean
value. A quotation builds typed syntax and proves agreement with a given
Lean expression. [Sorted HOL](#sorted-hol-and-lem) is a separate calculus
used by the HOL4 embedding.

* For a proof in Lean, start with [shallow formulas](#write-a-shallow-formula),
  [quotation](#interpret-and-quote) and [model assumptions](#what-a-standard-model-assumes).
* For a Lem program, see [what transfers](#what-transfers-from-lem) and
  [how to compile a link](logic/lem-link-equations.md).
* For changes of logic, see [signature extensions](#sequents-and-signature-extensions),
  [Isabelle/Pure](logic/isabelle-institutions.md) and [Isabelle/X](logic/isabelle-dialects.md).

## What transfers from Lem?

Start with the [source judgment](logic/lem-language.md) for original
files. The [realization theorem](logic/lem-language.md#from-a-source-derivation-to-the-three-target-rooms)
connects the selected declarations and their ordered obligations to the
three rooms below. Its open equation theorem also applies in individual
models with the required primitive laws.

**All three translations preserve and reflect consequence between Core
sentences of any checked Lem development.** Interpreting the
[original source expressions](logic/lem-isabelle.md#read-the-original-source-in-both-rooms)
requires additional laws. The target models are coherent families. One
interpretation supplies the symbol values and nominal carriers for every
component. Each sentence retains its own binding of slots to symbols and
type arguments. Satisfaction ranges over every assignment of small pointed
types and every local environment, including for polymorphic goals.

| Target | Compiler in `Lem.Development.Target` | Comorphism in `Lem.Development` |
| --- | --- | --- |
| [Internal HOL](logic/lem-targets.md) | `compileHOL` emits sequents. `holds_shallow_iff` reads them in the induced standard models in Lean. | `toHOL` |
| [HOL4](logic/logic-hol4.md#composing-the-lem-and-hol4-institutions) | `compileHOL4` emits typed sentences using a vocabulary supply `V`, by default `HOL4.FromLem.Family.generated`. | `toHOL4 V` |
| [Isabelle/HOL](logic/lem-isabelle.md) | `compileIsabelle` closes `Trueprop` judgments with Pure binders. | `toIsabelle` |

The [compilers](../../Silmaril/Logic/Lem/Development/Targets/Equations/Instances.lean)
take an `Elaboration.Build`, such as `d.development` from a
[Standard link](logic/lem-standard.md). The `_eq` theorems identify their
two output lists with the institutional translations. The `_correct`
theorems validate ordinary defining equations at the designated runtime.
Selected claims stay in the goal list and may be false.
`Target.goal_iff` compares each goal with its Core obligation on the
reduct to its declaration site. To transfer Lean proofs of the whole
list at runtime, use
[`lem_targets`](logic/lem-shallow.md#read-an-imported-definition-and-prove-the-whole-link).

For consequence, `linked b P C` starts from the import contract `C` and
checks primitive installations according to `P`. A
[comorphism](../../Silmaril/Logic/Lem/Development/Targets/Instances.lean)
translates sentences forward and reduces models back. Both operations
commute with development embeddings. A target model satisfies the
translation exactly when its reduct satisfies the source sentence.
**Every admitted Lem model also expands**, so a Lem countermodel transfers too.

For instance, compare two translations of the same build. Take any goal
`q` from `b.obligations` and any set `ps` of premises in the final fragment.

```lean
module
import Silmaril.Logic.Lem.Development.Targets.Equations.Instances

open Silmaril.Logic.Lem Development

example {t reg w fs} (b : Elaboration.Build t reg w fs)
    (P : InstallPolicy) (C : Contract w.frag)
    (ps : Set (Core.Sentence b.world.frag)) (q : Elaboration.Obligation b.world) :
    let S := linked b P C
    (hol.I.obj S).Entails (ToHOL.sentence '' ps) (ToHOL.sentence q.sentence) ↔
    (isabelle.I.obj S).Entails (ToIsabelle.translate '' ps) (ToIsabelle.translate q.sentence) := by
  intro S
  exact (hol_entails S ps q.sentence).symm.trans (isabelle_entails S ps q.sentence)
```

Use `hol4_entails S ps q.sentence V` for the third target.
[Separate links](logic/lem-cross-target.md) with different backend
directives can select different definitions. To compare consequence
across those links, [pair the selected obligations and their permitted
inputs](logic/lem-isabelle.md#compare-separately-selected-histories).
For equivalence, it suffices to find each input on either side a
partner that works for all the premises and the conclusion together.

### Composing translations and histories

* [`EquationCompiler.post`](../../Silmaril/Logic/Lem/Development/Targets/Equations/Defs.lean)
  transports equality through a further comorphism. Examples include
  HOL4 to sorted HOL and HOL sequents to Isabelle/HOL. Model expansion
  composes when both stages have it.
* [`EquationCompiler.solves_iff`](../../Silmaril/Logic/Lem/Development/Targets/Equations/Thms.lean)
  says that the equations determine the source reduct by evaluating
  definitions from the primitive inputs. `solves_append` checks the
  prefix on the reduct and the suffix in the final model. By
  `entails_iff`, the conclusion must hold in **every** ambient model
  with permitted inputs satisfying the equations and all translated
  premises. In the [regression](../../Silmaril/Logic/Lem/Development/Targets/Equations/Tests.lean),
  omitting one equation lets a model pass a Boolean instance and
  refute the polymorphic goal at `Unit`.
* [`goal_source_iff` and `definition_source_iff`](logic/lem-link-equations.md#compare-the-output-to-source-expressions)
  compare the output to a lexical source tree emitting the checked term.
  They require standard data and list operations and realization of the
  extended forms used. For consequence, justify those meanings throughout
  the model class. Re-evaluating an adapter's own code supplies no
  independent specification. The
  [conditional counterexample](../../Silmaril/Logic/Lem/Development/Targets/Equations/Source/Tests.lean)
  shows why the primitive laws matter.
* [`Standard.Denotation.admitted_iff`](logic/lem-standard.md#replace-history-equations-with-source-meanings)
  replaces selected definition equations by source clauses under their
  local laws. Keep every uncovered equation and all primitive policies.
  `complete_iff` removes the equation check when the clauses cover
  every emitted key. Recursive installations need their own
  [solution laws](logic/lem-link-equations.md#validate-installations-in-the-final-target-model).

### What requires a separate proof?

**Existence.** `runtime_exists` supplies a model of the equations with
the runtime inputs. For a chosen contract and policy, `expands_iff`
gives an admitted expansion of an input table exactly when that table
is permitted. An empty model class entails every goal.

**Proof.** A [checked target derivation](../../Silmaril/Logic/Lem/Development/Targets/Certificates.lean)
yields Lem consequence by soundness after its assumptions are justified.
To borrow extra axioms, `cover_inputs_iff` requires a simultaneous expansion
satisfying them all for each permitted input satisfying the reduced premises.
These results give no general procedure for deriving a semantically valid goal.

**One native theory.** In the [repeated-slot test](../../Silmaril/Logic/Lem/ToHOL/Examples.lean)
two slots refer to one Lem Boolean. They agree in every induced model.
An unrestricted HOL model sets one to true and the other to false.
Expansion can fail too. Lem can distinguish
[two default points](../../Silmaril/Logic/Lem/ToIsabelle/Examples.lean)
on the same carrier. A polymorphic constant taking only that carrier
as its type argument cannot represent both results.

The [shared compiler](../../Silmaril/Logic/Lem/ToHOL/Shared/Thms.lean)
merges repeated references across a checked history, including installations
and polymorphic claims. **One legal signature** serves the entire history.
For each permitted primitive table it gives **one model per pointed type
assignment**, shared by every row. `Schema.room_entails_iff` preserves and
reflects consequence in the admitted HOL room. `post_entails_iff` transports
it along a model-expansive comorphism, as in
[Isabelle/HOL](logic/lem-isabelle.md#polymorphic-histories-and-installations).

For **the original typed expressions**, use
[`ToHOL.Shared.Whole`](../../Silmaril/Logic/Lem/ToHOL/Shared/Whole.lean).
`denote` decodes a represented open term after type substitution.
`shallow_iff` compares the shared sequent with the goal tree selected
by a whole-source certificate. Both require the source operations to
be realized at the original declaration. The
[two-file example](logic/lem-isabelle.md#read-the-original-source-in-both-rooms)
discharges these laws and the installation policy, and compares
consequence in both admitted rooms.

Entailment in the unrestricted native room also suffices once all additional
assumptions are justified in those models. The converse needs more.
For [ground ordinary histories](logic/lem-isabelle.md#ground-histories-and-unrestricted-models)
the [readback corridor](../../Silmaril/Logic/Lem/ToIsabelle/Shared/Rooms.lean)
proves it under carrier and input conditions. For installed datatypes the
ordinary equations alone can admit a faulty constructor. Finite observations
alone do not cover universal schemas. Neither these results nor
[checks of emitted terms](logic/lem-emitted.md) verify the stock printers.

## Write a shallow formula

At a fixed valuation, a HOL function is a Lean function. A HOL Boolean is a
value of `Carrier.bool`. Use `Carrier.Truth b` to assert it in Lean and
`Carrier.ofProp P` to represent a Lean proposition as a Boolean. Each
conversion undoes the other, up to logical equivalence or Boolean equality.

```lean
module

public import Silmaril.Logic.HOLLight.Shallow.Thms

open Silmaril.Logic.HOLLight
open scoped Silmaril.Logic.HOLLight.Shallow

universe u

example (A : Carrier.{u}) (P : A → Carrier.bool.{u}) :
    Carrier.Truth ((∃ₕ x : A, P x) ⟹ₕ P (εₕ y : A, P y)) := by
  rw [Carrier.truth_imp, Carrier.truth_ex]
  exact fun ⟨_, hx⟩ => Carrier.choose_spec P hx
```

The scoped binders `∀ₕ`, `∃ₕ` and `εₕ` take a carrier and a Boolean body.
`=ₕ`, `¬ₕ`, `∧ₕ`, `∨ₕ` and `⟹ₕ` return HOL Booleans. Application and
lambda abstraction use ordinary Lean syntax. The [truth lemmas](../../Silmaril/Logic/HOLLight/Semantics/Boolean.lean)
let `simp` turn the connectives and quantifiers into Lean propositions.

## Interpret and quote

`Checked sig Γ A` pairs a locally nameless term with a proof of
`HasType sig Γ term A`. Its `denote M ρ ν η` takes a model, a valuation of
type variables, an assignment to free variables and values for the bound
context `Γ`. Index zero is the innermost binder. An empty `Γ` still allows
free variables. `Checked.eval_iff` identifies the unique value of the deep
evaluation relation. `denote_app`, `denote_lam` and `denote_open` give
application, abstraction and capture-avoiding substitution in Lean.

In the other direction, specify one Lean function of these four arguments,
of type `Shallow.Term sig Γ A`. A `Shallow.Quote sig Γ A e` gives a single
checked term for `e` across all models and valuations at the chosen universe.
The constructors assemble the evaluation proof from those of the parts.

```lean
module

public import Silmaril.Logic.HOLLight.Shallow.Thms

open Silmaril.Logic.HOLLight

universe u

def quoteId {sig : Signature} {A : Ty} (wf : A.WellFormed sig.tyOps) :
    Shallow.Quote.{u} sig [] (.arr A A) (fun _ _ _ _ => id) :=
  Shallow.Quote.lam wf (Shallow.Quote.bvar (Γ := [A]) 0 rfl wf)

example {sig : Signature} {A : Ty} (wf : A.WellFormed sig.tyOps) :
    (quoteId.{u} wf).term = Tm.identity A := rfl
```

* `Quote.denote_toChecked` recovers the specified Lean function extensionally.
  `Quote.ofChecked` accepts any checked term and `toChecked_ofChecked` recovers
  that exact syntax. Several terms can denote the same function.
* `Quote.user` takes a declaration lookup, a well-formed scheme, and the
  right number of well-formed type arguments. `Quote.tySubst` and
  `Checked.denote_tySubst` pull back both environments. Two free variables
  with the same name and different types can coincide after instantiation.
* `Quote.holds_iff` reads a Boolean quotation as a Lean proposition.
  `Quote.sound` gives that proposition from a kernel derivation, a model
  satisfying the object theory and a valuation satisfying the hypotheses.

Quotation is explicit. There is no automatic reifier for arbitrary Lean
functions, and a proof of the shallow proposition does not by itself produce
a kernel derivation. The [selection example](../../Silmaril/Logic/Consequence/HOL/Standard/Examples.lean)
quotes a Lean function, derives its HOL term using `Derives.selection` and
applies `Quote.sound`.

## What a standard model assumes

* A [`Carrier.{u}`](../../Silmaril/Logic/HOLLight/Semantics/Type.lean) packages
  a type in `Type u` with `Nonempty`. A model lives in `Type (u+1)`.
  In any one interpretation all carriers use the same universe.
  `bool` and `ind` denote lifted `Bool` and `Nat`. Arrows denote full Lean
  function spaces, with actual equality, including extensional equality of functions.
* Hilbert selection uses classical choice. If the predicate holds anywhere,
  the chosen value satisfies it. Otherwise the result is an unspecified
  inhabitant. Denotation and propositional truth tests are noncomputable.
* A [`Model`](../../Silmaril/Logic/HOLLight/Semantics/Term.lean) interprets type
  operators on lists of carriers and constants on their scheme's semantic
  type arguments. The raw interpretations are total. Typing checks operator
  arities, the scope of the scheme and each instance. `Signature.Valid` checks
  all declarations. A quotation needs these checks only for the symbols it
  uses. Polymorphism is schematic and imposes no parametricity law on a model.

[`Model.standard`](../../Silmaril/Logic/HOLLight/Consistency.lean) interprets
the initial signature in every universe. `Model.models_classical` proves the
explicit eta, selection and infinity axioms in **every** such full-function
model. For infinity the witness is successor on lifted naturals.
`defaultModel S` expands the initial model with unit-valued type operators and
arbitrary constant instances.
[`classical_consistent_over`](../../Silmaril/Logic/Consequence/HOL/Standard/Thms.lean)
uses this witness at universe zero to rule out a hypothesis-free derivation
of falsity over any bare signature. This is consistency relative to
classical Lean.

For additional laws, supply an interpretation and prove `Models M Δ`. In the
[polymorphic example](../../Silmaril/Logic/Consequence/HOL/Standard/Examples.lean),
the scheme is `box : α → Box α` and both models use `Option α`.
The injectivity sequent holds for `some`. A constant `none` function refutes
it at the Boolean carrier. Thus the classical kernel cannot derive the law
from the declaration alone.

## Sequents and signature extensions

In [`Metatheory.HOL.inst`](../../Silmaril/Logic/Institution/Metatheory/HOL.lean),
models form a discrete category. `sat_iff_shallow` reads `H ⊢ p` as
`Seq.shallow`. At **each** valuation, truth of every member of `H` must imply
truth of `p` there. `logic_sound_shallow` gives this result from
`Derivable S Γ (H ⊢ p)` in any model satisfying the premise sequents `Γ`.
The calculus can reuse a sequent in `Γ` as is. Only hypothesis-free
sequents in `Γ` supply object axioms to a kernel derivation.

At the proposition level, `HOLProp.ofQuote` enters the existing
[consequence systems](logic/consequence.md#hol-hol). `meaning_ofQuote` gives truth
at one point. `seq` quantifies over all points, while `globalSeq` takes
premises valid at all valuations in a model. Object axioms must be valid in
this latter sense because kernel instantiation can change their variables.

A [signature extension](../../Silmaril/Logic/Institution/Metatheory/HOL/Semantics.lean)
appends operator arities and constant schemes, preserving their numeric
positions. `mapQuote` and `denote_reduct` preserve open-term values.
`Model.expand` keeps the total type interpretation and chooses inhabitants for
new constants. Its reduct is exactly the original model. Hence
`entails_map_iff` preserves and reflects semantic consequence on old
sequents. [`LogicalSystem.onPresentations_sound`](../../Silmaril/Logic/Institution/Specification/Logic/Thms.lean)
lifts soundness to theories. New axioms can exclude old countermodels
and destroy reflection.

## Sorted HOL and Lem

The [Lem core](logic/lem-core.md) lowers to the separate sorted calculus
`Logic.HOL`. Its [checked interface](../../Silmaril/Logic/HOL/Intrinsic.lean)
uses `HasType.value` with `FamilyModel` and `TermModel` instances. Primitive
typing must be unique. `Intrinsic.entails_iff_value` reads an open sequent
as an implication at each free and bound assignment. `Intrinsic.Proves.sound_value`
and `Intrinsic.EqTm.sound_value` transfer checked certificates to Lean.

[`Lem.Core.ToHOL.eval_iff`](../../Silmaril/Logic/Lem/Core/ToHOL/Thms.lean)
identifies the unique value of every lowered Core term with the encoding
of its Lean value. Here `entails_iff` compares **open** sequents in the
same context, at one type assignment in the induced model.

The [sorted model](../../Silmaril/Logic/HOL/Semantics.lean) uses small
pointed carriers, a designated default for selection without a witness, and
predicate erasure for subtypes. Abstraction and representation act as
identities. The Lem lowering uses neither subtypes nor selection.

The [sequent lowering](logic/lem-targets.md) covers the same linked Lem
terms. `Lem.ToHOL.Represents.sorted_iff` relates the sorted evaluator to
the shallow HOL Light value through a carrier equivalence.
`Lem.ToHOL.entails_of_proves` transfers a sorted certificate to semantic
consequence in a family of HOL rooms induced by one Lem interpretation.
`Lem.ToHOL.Represents.entails_of_derivable` borrows a HOL Light proof at
a common specialization. These results leave proof reconstruction between
the kernels and translation of arbitrary sorted terms open.

## Related developments and limits

* [Kernel soundness](../../Silmaril/Logic/HOLLight/Soundness/Thms.lean) covers
  ten primitive rules and the explicit object-theory rule. The executable
  [type checker](../../Silmaril/Logic/HOLLight/Check/Thms.lean) accepts exactly
  the typed terms. [S-expressions](../../Silmaril/Logic/HOLLight/SExp/Thms.lean)
  round-trip term bytes. [`holRoom_sat_iff_shallow`](../../Silmaril/Logic/Consequence/Concrete/Thms.lean)
  applies the shallow interpretation to a concrete sequent through its existing corridor.
* [Consilience](../../Silmaril/Logic/Institution/Metatheory/Consilience.lean)
  relates a second proof-tree presentation to the kernel, preserving and
  reflecting provability. Its [arithmetic example](../../Silmaril/Logic/HOLLight/Consilience/NatArithmetic.lean)
  models seven Robinson axioms and proves `1 + 1 = 2`. The CSLib adapters,
  propositional proof translation and finite-context deduction theorem are
  exported from `Logic.HOLLight`.
* [TypeDefinition](../../Silmaril/Logic/HOLLight/TypeDefinition/Thms.lean)
  constructs a predicate subtype given a witness, with abstraction and
  representation laws. The kernel has no general type-definition rule.

The results concern the internal calculi. Soundness gives no completeness
theorem for full-function models or equivalence with a prover implementation.

## Build and references

```sh
lake build --wfail +Silmaril.Logic.Consequence.HOL.Standard.Examples \
  +Silmaril.Logic.HOLLight +Silmaril.Logic.HOLLight.TypeDefinition.Thms \
  +Silmaril.Logic.HOL.Intrinsic +Silmaril.Logic.Lem.Core.ToHOL.Thms \
  +Silmaril.Logic.Lem.ToHOL.Examples +Silmaril.Logic.Consequence.Concrete.Thms \
  +Silmaril.Logic.Lem.Development.Targets.Equations.Tests
```

The primitive-rule and object-axiom references are HOL Light's
[`fusion.ml`](https://github.com/jrh13/hol-light/blob/d30e8239887b2348a063f82232a864de1cc2df15/fusion.ml),
[`class.ml`](https://github.com/jrh13/hol-light/blob/d30e8239887b2348a063f82232a864de1cc2df15/class.ml)
and [`nums.ml`](https://github.com/jrh13/hol-light/blob/d30e8239887b2348a063f82232a864de1cc2df15/nums.ml).
[The bibliography](../../references.bib) records their exact hashes and the institution references.
