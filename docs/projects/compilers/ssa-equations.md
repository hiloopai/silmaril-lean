# Equations for Neel Krishnaswami’s calculi

**Neel Krishnaswami** developed the calculi, translations and semantics in
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The institution construction and proofs described here are new Silmaril work.
They make explicit what it means to interpret a typed equation under a change
of vocabulary. They make no corrections to Krishnaswami’s definitions.

## Typed equations with a local vocabulary

Import [Thms](../../../Silmaril/SSA/CalculusInstitution/Thms.lean).
Names below are in `Silmaril.SSA.CalculusInstitution`.

* `Language` gives the judgment and terms at each signature. An `Equation`
  has one judgment and two terms. In a calculus with binders the judgment
  can include the whole typing context.
* A `Sentence L S` consists of a local signature `X`, a map `X ⟶ S` and a
  native equation over `X`. Use `Equation.native` for the identity map.
  `Sentence.map` postcomposes the map. The local syntax stays intact.
  `Sentence.map_native` says every sentence is obtained this way.
* `Semantics` takes a contravariant functor to categories of models and a
  typed evaluator. `room` reduces the model along the sentence's map and
  compares the two denotations. `sat_native`, `satisfaction` and
  `unique_extension` show that this is the unique satisfaction predicate
  extending native equality and satisfying the institution law. `inst`
  bundles the result. Reducts act on morphisms as well as objects.
* `Semantics.comorphism` lifts local equation translations compatible with a
  natural translation of models. `entails_iff` reflects and preserves
  semantic consequence for signature inclusions with a retraction.

Explicit maps cost an extra universe when signatures are large. Different
local presentations of the same equation remain distinct sentences. The
generic construction requires neither a renamer for raw syntax nor an
equational completeness assumption.

## Signatures and judgments

[Signature](../../../Silmaril/SSA/CalculusInstitution/Signature.lean) uses
Krishnaswami's `SSA.Sig` from `lean/SSA/Iter/Syntax.lean` directly.
`SigMap S T` sends each base sort to an arbitrary data type over `T`.
`substTy` extends this assignment through unit, zero, binary products
and sums. Pure and effectful instructions map separately, with equalities
for both endpoints of each profile. There is no injectivity requirement.
`substTy_id` and `substTy_comp` prove the substitution laws by induction.
`SigMap.signatureCategory` uses them for the category laws. Maps compose
in diagram order. They preserve the binary tree of constructors around
substituted sorts. No padding or reassociation is implicit.

[Syntax](../../../Silmaril/SSA/CalculusInstitution/Syntax.lean) packages
the judgments of `lean/SSA/{Iter,Lab,EEC}/Syntax.lean` without converting
terms to a second syntax. Use `direct ε`, `labels`, `Enriched.values` and
`Enriched.computations`. A label equation includes the stoup and the
label or region result. An EEC† computation has an optional stoup.
All four languages accept `Equation.native` and `Sentence.map`.

## Diagram models

[Diagram](../../../Silmaril/SSA/CalculusInstitution/Diagram.lean) uses
categories as signatures, functors as models and natural transformations
as model morphisms. A signature functor precomposes each model.
`Diagram.inline` applies it directly to both parallel arrows.
`sat_inline` compares this with reduct semantics. `valid_self_iff` uses the
identity model to separate unequal arrows. `preserves` and `reflects`
explain the roles of epic and monic components of diagram morphisms.

`Diagram.monadic T` takes diagrams in Mathlib's Kleisli category.
`kleisliComorphism` goes from base-category equations to Kleisli equations.
Its model map goes back by postcomposition with the Kleisli right adjoint.
`recover` precomposes the extension of an arrow with the unit to recover
the arrow, proving faithfulness for any monad. Diagram models alone place
no iteration laws on a monad.

## Sources and checks

Krishnaswami's `notes/proofs.md` §§1, 3 and 8 and `notes/ssa.md` §§2–4
motivate the use of typed parallel terms, categorical interpretations and
Kleisli semantics. For institutions see
[Goguen and Burstall (1992)](https://doi.org/10.1145/147508.147524) and
[Silmaril's room presentation](../../../Silmaril/Logic/Institution/Basic.lean).
The diagram construction uses
[Mathlib's Kleisli adjunction](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/Monad/Kleisli.html).

With the repository's pinned toolchain and dependencies, run

```sh
lake build --wfail +Silmaril.SSA.CalculusInstitution.Diagram +Silmaril.SSA.CalculusInstitution.Syntax
lake env leanchecker --fresh Silmaril.SSA.CalculusInstitution.Diagram
```
