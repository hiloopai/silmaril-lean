module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Separation.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Empty.Validity.Defs
import Silmaril.Proofs.SSA.Isotope.LetIter.Categorical.Ordered.Separation

/-! # Toward completeness of LetIter refinement: the equational base

The ordered model class of `OrderedLocallySmallValidity` (lawful chosen hom
preorders on the existing locally small coherent shared-tensor class) gives
the following.

- `equiv_of_refinement_empty`: over the empty primitive theory, every
  `Refinement` derivation is an exact `Equiv` derivation.
- `refinement_incomplete`: hence `Refinement` is incomplete for ordered
  validity even with no primitive refinements. The direct and sequenced
  aborts of an effectful empty scrutinee (`AbortCounterexample`) are ordered,
  in fact equal, in every lawful ordered model, but no `Refinement`
  derivation relates them. The obstruction is the equational base `Equiv`,
  not the order laws.
- `orderedValidity_of_refinement`: adding the abort-sequencing steps
  `AbortSequence` to any primitive theory `R` keeps refinement sound for
  ordered models satisfying `R`.
- `abortEquiv_iff_orderedValidity_empty`: for the empty primitive theory the
  repaired relation is complete. `Refinement` over `AbortSequence` alone is
  `AbortEquiv`, and ordered validity coincides with it. The proof
  specializes to the discrete order, which satisfies `Ordered.Laws`
  (`discreteLaws`), and uses the existing syntactic completeness
  `abortEquiv_iff_repairedLocallySmallValidity`.

Scope: with no primitive refinements, ordered validity is equational
validity, so this completeness says nothing about strict refinements.
For nonempty primitive theories closed under pure substitution, see
`Syntactic.refinement_iff_repairedOrderedValidity`. There the repaired
syntactic model, ordered by refinement, separates at the signature universe.
-/

public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered

open CategoryTheory
open Silmaril.Isotope.LetIter.LocallyNameless

section General

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Over the empty primitive theory, refinement is exact equivalence. -/
theorem equiv_of_refinement_empty {pe : ε} {Γ : Ctx Empty τ} {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ} (h : Refinement pe Γ (emptyTheory (Φ := Φ) (τ := τ)) β a b A) :
    Equiv pe Γ β a b A :=
  SeparationProofs.equiv_of_refinement_empty h

/-- The discrete hom preorder satisfies the ordered laws. -/
theorem discreteLaws (C : Type 1) [Category.{0} C] [PremonoidalCategory C] [Limits.HasFiniteCoproducts C]
    [Iteration C] : letI := discreteOrder C; Laws C :=
  SeparationProofs.discreteLaws C

/-- **Soundness of the repaired refinement**: primitive steps from `R` or
abort sequencing. -/
theorem orderedValidity_of_refinement (pe : ε) {R : TypedRelation Empty Φ τ} {n : Nat}
    {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (h : Refinement pe Γ₀ (fun γ x y B => R γ x y B ∨ AbortSequence Γ₀ γ x y B) β a b A)
    (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A) :
    OrderedLocallySmallValidity pe R da db :=
  SeparationProofs.orderedValidity_of_refinement pe h da db

/-- **Completeness for the empty primitive theory.** -/
theorem abortEquiv_iff_orderedValidity_empty (pe : ε) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ}
    (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A) :
    AbortEquiv pe Γ₀ β a b A ↔ OrderedLocallySmallValidity pe emptyTheory da db :=
  SeparationProofs.abortEquiv_iff_orderedValidity_empty pe da db

end General

namespace Counterexample

open AbortCounterexample

local instance : HasTy Bool (Ty Empty) := signature.hasTy
local instance : HasEff Bool Bool := signature.hasEff

/-- **`Refinement` is incomplete for ordered validity**, already for the empty
primitive theory. -/
theorem refinement_incomplete :
    OrderedLocallySmallValidity false emptyTheory directAbortDerivation sequencedAbortDerivation ∧
      ¬ Refinement false (Ctx.nil : Ctx Empty (Ty Empty)) emptyTheory .nil
        (.abort (.op true .unit)) (.let₁ (.op true .unit) (.abort (.bv 0))) Ty.unit :=
  SeparationProofs.Counterexample.separation

end Counterexample

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered
