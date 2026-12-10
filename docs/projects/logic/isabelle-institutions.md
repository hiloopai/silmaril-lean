# Isabelle/Pure and axiom extensions

This development models a fragment of Pure over Silmaril's HOL term language.
Each choice of object axioms gives an institution and a sound deduction system.
Adding axioms restricts models. The four-schema Isabelle/HOL presentation
admits a translation of the existing HOL Light sequent institution.
The [native extension](isabelle-hol.md) adds extensionality, Boolean
cases, definite description and Hilbert choice. Its inclusion induces
an isomorphism of institutions over the same standard models.

To vary the object logic, see [Isabelle/X dialects](isabelle-dialects.md).
That construction makes the family part of a signature or a model,
recovers these fixed-family rooms and relates proof to model consequence.

Import [`Silmaril.Logic.Isabelle.Institution.Thms`](../../../Silmaril/Logic/Isabelle/Institution/Thms.lean).
Names below are relative to `Silmaril.Logic.Isabelle`, except for the generic
[`Institution.AxiomFamily`](../../../Silmaril/Logic/Institution/AxiomFamily/Thms.lean)
in `Silmaril.Logic`.

The [shallow Isabelle/HOL API and Lem translation](lem-isabelle.md) use
these rooms to interpret checked expressions, definition equations and
universally closed assertions. That guide distinguishes proof transfer in a
single room from consequence across coherent families of specializations.

## Two levels of proposition

The [quotation guide](isabelle-quotations.md) shows how to write these
judgments in Lean and obtain either checked syntax or its shallow meaning.

[`Pure.Formula`](../../../Silmaril/Logic/Isabelle/Pure/Defs.lean) represents
syntax of type `prop`. `Pure.Sentence S` requires a well-formed formula with
no unbound de Bruijn indices. Free parameters are allowed.

| Isabelle notation | Representation | Meaning at one valuation |
| --- | --- | --- |
| `Trueprop p` | `.trueprop p` | Apply the model's judgment to the value of the object term `p :: bool` |
| `P ⟹ Q` | `.imp P Q` | Implication of meta-propositions |
| `s ≡ t` | `.eq A s t` | Object terms of type `A` have the same value |
| `P ≡ Q` | `.propEq P Q` | Meta-propositions are equivalent |
| `⋀x. P x` | `.all A body` | The body holds for every value of the object type `A` |

For instance, `Trueprop (p ⟶ q)` judges one Boolean term.
`Trueprop p ⟹ Trueprop q` applies meta-implication to two judgments.
Their connection requires object rules.

A model pairs a standard `HOLLight.Model` with an arbitrary predicate on
lifted Booleans. The object semantics already fixes equality, two-valued
Booleans, nonempty carriers, full function spaces and choice. `Pure.Valid`
quantifies over type valuations, free object variables and free proposition
parameters. The model category is discrete. Signatures are `HolSig`, ordered
by prefix extension of the type-operator and constant declarations.
A signature extension preserves syntax and restricts the object model.
[`holds_reduct_iff`](../../../Silmaril/Logic/Isabelle/Pure/Thms.lean) proves
invariance even inside binders.

## Two ways to extend a logic

A signature map adds vocabulary. An axiom inclusion keeps the vocabulary and
adds rules. `Axioms` is a Mathlib `Subfunctor` of the sentence functor.
It assigns a set of well-typed sentences to each signature, stable under
signature maps. The order is pointwise syntactic inclusion.

* `rooms A` sends signatures to rooms and signature maps to corridors.
  It uses `Presentation`, `Theory.ofPresentation` and `Theory.institution`.
  Models form the full subcategory satisfying the axioms. Semantic closure
  leaves this model class unchanged.
* `family` sends axiom families to `CoIns`, the category of institutions and
  comorphisms. For `A ≤ B` the comorphism fixes signatures and sentences.
  Its model functor goes from `B` to `A`. It retains underlying objects and
  arrows, and commutes with signature reducts. `AxiomFamily.atSignature`
  gives the corresponding functor into rooms at a single signature.
* `AxiomFamily.restrict_id`, `restrict_comp` and `satisfaction` express the
  laws of restriction. By `entails_iff`, consequence from `Γ` in the room
  of `A` is base consequence from `A.obj S ∪ Γ`.

The empty extension has a room functor naturally isomorphic to the base
(`AxiomFamily.emptyIso`). Its axiom family is initial because there is exactly
one inclusion from the empty sets to any family (`pureInitial`).
`relativeFamily` remembers each canonical comorphism from `pure`.
In `Under pure` the empty extension carries the identity comorphism.
The commuting triangle forces the outgoing arrow to be the specified
comorphism of the target (`pureInitialUnder`).

In unrestricted `CoIns` this uniqueness fails (`pure_not_initial`).
Composing `HOL.fromPure` with the source translation
`P ↦ (P ⟹ P) ⟹ P` gives a distinct arrow to the very same extension.
Truth is preserved, but the sentence trees differ.

## What soundness assumes

`Pure.Derives E Γ H p` distinguishes global sentences `E`, a bound object
context `Γ` and local assumptions `H`. The rules cover hypotheses, reuse of
theorems, implication, propositional equality, object reflexivity and
substitution, and universal introduction and elimination. Generalization
shifts all well-typed local assumptions past the new binder. Substitution
lifts under both meta-binders and object lambdas.

`Pure.Derives.sound` requires a derivation, a model validating every member
of `E` at all valuations, and truth of `H` at the valuation of the conclusion.
`logic_sound A` packages soundness for global premises in the restricted
rooms, in every model universe. `inclusion h` also preserves derivations.
Arbitrary added axioms can have no models. Soundness alone gives no consistency
or conservativity guarantee for them.

## The Isabelle/HOL fragment

[`HOL.axioms`](../../../Silmaril/Logic/Isabelle/Institution/Defs.lean)
selects all well-typed instances of `refl`, `eq_reflection`, `impI` and `mp`.
Object equality and implication use the HOL Light encodings.
`HOL.models_iff` proves that satisfying the four schemas is equivalent to
interpreting the judgment as Boolean truth. Reflexivity forces acceptance of
true, and reflection on `True = False` rules out acceptance of false.
Conversely, `HOL.expand_models` validates all four schemas for every
standard object model.

`HOL.fromHOL` translates a HOL Light sequent `{p, q} ⊢ r` into a chain such as
`Trueprop p ⟹ Trueprop q ⟹ Trueprop r`. The order comes from `Finset.toList`.
Universal closure applies to the entire chain, keeping the local hypotheses
at the same valuation as the conclusion. The reduct forgets the judgment.
Every source model expands (`HOL.modelExpansive`), so `HOL.entails_iff`
preserves and reflects **semantic** consequence of sequents.
`HOL.derivable_sound` transfers HOL Light kernel soundness to semantic
consequence in the target. The [sequent comparison](isabelle-logics.md#hol-sequents)
identifies the native institution with the image of this translation in
the extended HOL presentation. Neither result translates HOL Light proof trees.

## Checked examples

```lean
module
import Silmaril.Logic.Isabelle.Institution.Examples

open CategoryTheory Silmaril.Logic.Isabelle

example (A : Axioms) : (logic.{0} A).Sound := logic_sound A

example : family.{0}.map (homOfLE (bot_le : ⊥ ≤ Examples.truthOnly)) ≫
    family.map (homOfLE Examples.truthOnly_le) = HOL.fromPure :=
  (family.map_comp _ _).symm

example : ¬ (logic.{0} HOL.axioms).Derives Examples.initial ∅ Examples.falsity :=
  Examples.hol_not_derives_falsity
```

The [examples](../../../Silmaril/Logic/Isabelle/Institution/Examples.lean)
also derive `⋀x. x ≡ x` and `Trueprop (p ⟶ p)`. In `Examples.boolSubst`,
reflection turns the local premise `Trueprop (p = q)` into `p ≡ q`.
Pure substitution then carries `Trueprop p` to `Trueprop q`.

At the initial signature,
the judgment rejecting both Booleans witnesses that the empty extension
cannot derive `Trueprop True`. The HOL extension derives it, and the expanded
standard model refutes `Trueprop False`.

Build the examples and check the principal declarations against
[`policy.toml`](../../../policy.toml) with the pinned toolchain.

```sh
lake build --wfail +Silmaril.Logic.Isabelle.Institution.Audits
```

## Boundaries and sources

The signature and term language are those of [Silmaril's HOL embedding](../logic-hol.md).
There is no general Pure term type containing `prop`, quantification over
`prop`, sort or type-class system, schematic instantiation, Isabelle parser,
proof replay or completeness theorem. The deduction rules omit general
βη conversion. [`HOL.Native`](isabelle-hol.md#what-the-theory-presents)
derives object substitution for locally closed operands and supplies
the additional universally closed rule instances. Relating the
derivations to Isabelle proof terms remains open.

The rule names and the judgment come from Isabelle's
[`HOL.thy`](https://github.com/isabelle-prover/mirror-isabelle/blob/ad640156771c19de787b9931c865089f9e1fd340/src/HOL/HOL.thy#L88-L126),
[primitive rules](https://github.com/isabelle-prover/mirror-isabelle/blob/ad640156771c19de787b9931c865089f9e1fd340/src/HOL/HOL.thy#L217-L233)
and [reflection rule](https://github.com/isabelle-prover/mirror-isabelle/blob/ad640156771c19de787b9931c865089f9e1fd340/src/HOL/HOL.thy#L719-L722).
See also [Pure's kernel](https://github.com/isabelle-prover/mirror-isabelle/blob/ad640156771c19de787b9931c865089f9e1fd340/src/Pure/thm.ML)
and [the institution of theories](../../../Silmaril/Logic/Institution/Theory.lean).
