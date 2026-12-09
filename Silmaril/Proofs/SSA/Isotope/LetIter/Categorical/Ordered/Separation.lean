module

public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Separation.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.AbortSequence.Thms
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Empty.Validity.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Empty.Thms

/-! # Proofs: ordered validity separates `Refinement` from its repair -/

public section

namespace Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.LocallyNameless

namespace SeparationProofs

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

theorem equiv_of_refinement_empty {pe : ε} {Γ : Ctx Empty τ} {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ} (h : Refinement pe Γ (emptyTheory (Φ := Φ) (τ := τ)) β a b A) :
    Equiv pe Γ β a b A :=
  Refinement.least
    { equiv := id
      primitive := fun h _ _ => h.elim
      trans := .trans
      op := .op
      let₁ := .let₁
      pair := .pair
      let₂ := .let₂
      inl := .inl
      inr := .inr
      case := .case
      abort := .abort
      iter := .iter } h

theorem discreteLaws (C : Type 1) [Category.{0} C] [PremonoidalCategory C] [HasFiniteCoproducts C]
    [Iteration C] : letI := discreteOrder C; Laws C := by
  let _ := discreteOrder C
  exact
    { comp_mono := fun {_ _ _ f f' g g'} (hf : f = f') (hg : g = g') =>
        (by subst hf hg; rfl : f ≫ g = f' ≫ g')
      whiskerLeft_mono := fun X {_ _ f g} (h : f = g) => (by subst h; rfl : X ◁ f = X ◁ g)
      desc_mono := fun {_ _ _ f f' g g'} (hf : f = f') (hg : g = g') =>
        (by subst hf hg; rfl : coprod.desc f g = coprod.desc f' g')
      iterate_mono := fun {_ _ f g} (h : f = g) => (by subst h; rfl : iterate f = iterate g) }

theorem orderedValidity_of_refinement (pe : ε) {R : TypedRelation Empty Φ τ} {n : Nat}
    {β : BoundCtx τ n} {a b : Tm Empty Φ n} {A : τ}
    (h : Refinement pe Γ₀ (fun γ x y B => R γ x y B ∨ AbortSequence Γ₀ γ x y B) β a b A)
    (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A) :
    OrderedLocallySmallValidity pe R da db := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord L coh shared pure hR
  let _ := ord
  exact denote_le_of_refinement_shared J L M coh shared pure
    (fun hxy dx dy => hxy.elim (fun r => hR r dx dy) fun s => le_of_eq
      (denote_abortEquiv_of_coherent_shared_tensor J M coh shared pure
        (.primitive s dx.toHasType dy.toHasType) dx dy)) h da db

theorem abortEquiv_iff_orderedValidity_empty (pe : ε) {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ}
    (da : Derivation Φ Γ₀ β a A) (db : Derivation Φ Γ₀ β b A) :
    AbortEquiv pe Γ₀ β a b A ↔ OrderedLocallySmallValidity pe emptyTheory da db := by
  constructor
  · intro h
    exact orderedValidity_of_refinement pe (Refinement.monotone (fun s => Or.inr s) h) da db
  · intro h
    refine (Syntactic.abortEquiv_iff_repairedLocallySmallValidity pe da db).2 ?_
    intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coh shared pure
    exact h J M (discreteOrder C) (discreteLaws C) coh shared pure (fun r => r.elim)

end SeparationProofs

namespace SeparationProofs.Counterexample

open AbortCounterexample

local instance : HasTy Bool (Ty Empty) := signature.hasTy
local instance : HasEff Bool Bool := signature.hasEff

theorem separation :
    OrderedLocallySmallValidity false emptyTheory directAbortDerivation sequencedAbortDerivation ∧
      ¬ Refinement false (Ctx.nil : Ctx Empty (Ty Empty)) emptyTheory .nil
        (.abort (.op true .unit)) (.let₁ (.op true .unit) (.abort (.bv 0))) Ty.unit :=
  ⟨(abortEquiv_iff_orderedValidity_empty false directAbortDerivation sequencedAbortDerivation).1
      (AbortEquiv.sequence (.op .unit)),
    fun h => exact_abortSequence_unprovable (equiv_of_refinement_empty h)⟩

end SeparationProofs.Counterexample

end Silmaril.Isotope.LetIter.Semantics.Categorical.Ordered
