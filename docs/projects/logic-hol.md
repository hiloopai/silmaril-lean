# HOL in Lean

Use [`Silmaril.Logic.HOLLight`](../../Silmaril/Logic/HOLLight.lean) for the HOL
institution, schematic polymorphism and the shallow Lean embedding. A checked
HOL term denotes a Lean value. A **quotation** builds checked syntax for a
Lean expression and proves that both have the same value in every environment.

| Entry point | Use |
| --- | --- |
| [`HOLLight.Shallow.Defs`](../../Silmaril/Logic/HOLLight/Shallow/Defs.lean) and [`Thms`](../../Silmaril/Logic/HOLLight/Shallow/Thms.lean) | Write shallow expressions, quote them and interpret open terms |
| [`Institution.Metatheory.HOL`](../../Silmaril/Logic/Institution/Metatheory/HOL.lean) | Interpret sequents, extend signatures and transport soundness |
| [`Consequence.HOL.Standard.Thms`](../../Silmaril/Logic/Consequence/HOL/Standard/Thms.lean) and [`Examples`](../../Silmaril/Logic/Consequence/HOL/Standard/Examples.lean) | Use quotations as propositions and construct models and countermodels |
| [`Logic.HOL`](../../Silmaril/Logic/HOL.lean) | Work in the separate sorted, intrinsically scoped calculus with pointed carriers and predicate erasure |
| [Isabelle/X dialects](logic/isabelle-dialects.md#native-logics-and-abstract-constructions) | Recover HOL sequent consequence by fixing the HOL presentation or requiring its declarations in a model |
| [Lem to HOL](logic/lem-targets.md) | Compile a linked assertion to a HOL sequent, interpret it in Lean and borrow proofs |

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
arbitrary constant instances. `classical_consistent_over` uses this witness at
universe zero to rule out a hypothesis-free derivation of falsity over any
bare signature. These are relative consistency results in classical Lean.
The [kernel examples](../../Silmaril/Logic/HOLLight/Examples.lean) also show
a derivation of excluded middle, free-variable collisions and interpretations
at two universes.

For additional laws, supply an interpretation and prove `Models M Δ`. In the
[polymorphic example](../../Silmaril/Logic/Consequence/HOL/Standard/Examples.lean),
the scheme is `box : α → Box α` and both models use `Option α`.
The injectivity sequent holds for `some`. A constant `none` function refutes
it at the Boolean carrier. Thus the classical kernel cannot derive the law
from the declaration alone.

## Sequents and signature extensions

The [logic graph](logic-graph.md) uses `Metatheory.HOL.inst` at
`logic.institution.metatheory.hol.institution`. Its models form a discrete
category. `sat_iff_shallow` identifies satisfaction of `H ⊢ p` with
`Seq.shallow`. At **each** valuation, truth of every member of `H` must imply
truth of `p` there. `logic_sound_shallow` assumes institutional derivability
from a set of sequents and satisfaction of those sequents in the given model.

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
sequents. Imposing new axioms or prescribing new interpretations requires a
separate expansion argument to retain reflection. For theories presented by
axioms, [`LogicalSystem.onPresentations_sound`](../../Silmaril/Logic/Institution/Specification/Logic/Thms.lean)
lifts soundness to the restricted model classes. Showing that one of these
classes is inhabited remains a separate obligation.

## Sorted HOL and Lem

The [Lem core](logic/lem-core.md) lowers to the separate sorted calculus
`Logic.HOL`. Its [checked interface](../../Silmaril/Logic/HOL/Intrinsic.lean)
uses `HasType.value` with `FamilyModel` and `TermModel` instances. Primitive
typing must be unique. `Intrinsic.entails_iff_value` reads an open sequent
as an implication at each free and bound assignment. `Intrinsic.Proves.sound_value`
and `Intrinsic.EqTm.sound_value` transfer checked certificates to Lean.

The following client recovers the interpreted value of **any** lowered Lem
core term under the induced models.

```lean
module

public import Silmaril.Logic.HOL.Intrinsic
public import Silmaril.Logic.Lem.Core.ToHOL.Thms

open Silmaril.Logic Silmaril.Logic.Lem.Core

example {tm : TypeModel} {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}
    (M : Model F) (δ : TyEnv n) (ν : @HOL.FreeEnv _ (ToHOL.families F δ))
    (t : Term F Γ a) (ρ : Env δ Γ) :
    letI := ToHOL.families F δ
    letI := ToHOL.primitives M δ
    (ToHOL.checked t).typing.value ν (ToHOL.env F δ ρ) = ToHOL.encode F δ a (t.eval M δ ρ) := by
  letI := ToHOL.families F δ
  letI := ToHOL.primitives M δ
  exact ((ToHOL.checked t).eval_iff_value ν _ _).mp ((ToHOL.eval_iff M δ ν t ρ _).mpr rfl)
```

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

The results concern the internal calculi. A source-language lowering needs
a correspondence proof and model obligations for its extra declarations.
No completeness theorem for full-function models, executable proof-certificate
checker or equivalence with an external prover's implementation is claimed.

## Build and references

```sh
lake build --wfail +Silmaril.Logic.Consequence.HOL.Standard.Examples \
  +Silmaril.Logic.HOLLight +Silmaril.Logic.HOLLight.TypeDefinition.Thms \
  +Silmaril.Logic.HOL.Intrinsic +Silmaril.Logic.Lem.Core.ToHOL.Thms \
  +Silmaril.Logic.Lem.ToHOL.Examples +Silmaril.Logic.Consequence.Concrete.Thms
```

The primitive-rule and object-axiom references are HOL Light's
[`fusion.ml`](https://github.com/jrh13/hol-light/blob/d30e8239887b2348a063f82232a864de1cc2df15/fusion.ml),
[`class.ml`](https://github.com/jrh13/hol-light/blob/d30e8239887b2348a063f82232a864de1cc2df15/class.ml)
and [`nums.ml`](https://github.com/jrh13/hol-light/blob/d30e8239887b2348a063f82232a864de1cc2df15/nums.ml).
[The bibliography](../../references.bib) records their exact hashes and the institution references.
