module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Uniformity.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.StructuralValues.Freyd.Iteration.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.StructuralUniformityClosure

/-! # Typed inference and quotient uniformity -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.Extension.Singleton.Uniformity

open CategoryTheory CategoryTheory.Limits

universe u v
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {Seed : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop}
  {State : MorphismProperty (Paper.TypeCategory (τ := τ) Φ)}

local notation "Q" => TypeCategory (Least Seed State)
local notation "π" => projection (Least Seed State)

/-- The least relation is closed under all of its rules, including uniformity
with a square derived in the least relation. -/
theorem closed : Closed Seed State (Least Seed State) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.StructuralUniformityClosure.closed

/-- Eliminate a derivation into any native relation satisfying the rules. -/
theorem Least.le {R : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop}
    (closedR : Closed Seed State R) {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (h : Least Seed State Γ r s L) : R Γ r s L :=
  h R closedR

/-- The least relation has exactly typed endpoints. -/
theorem Least.typed {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (h : Least Seed State Γ r s L) : HasType Γ r L ∧ HasType Γ s L :=
  h.le ⟨Extension.Eqv.typed, by
    intro A D B f g p hp square r s hr hs hf hg
    exact ⟨hr.hasType, hs.hasType⟩⟩

/-- Using the least relation as a singleton seed adds no equations. -/
theorem eqv_iff {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (hr : HasType Γ r L) (hs : HasType Γ s L) :
    Extension.Eqv (Least Seed State) Γ r s L ↔ Least Seed State Γ r s L :=
  ⟨fun h => closed.contextual (h.mapSeed Or.inr), .extra hr hs⟩

/-- Quotient exactness reads a projected equality as a typed premise of the rule. -/
theorem project_eq_iff {A B : Paper.TypeCategory (τ := τ) Φ} (f g : A ⟶ B) :
    (π).map f = (π).map g ↔ OnArrows (Least Seed State) f g :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.StructuralUniformityClosure.project_eq_iff f g

/-- Every commuting square in the chosen quotient is uniform for a projected
state map covered by the rule. The steps may be arbitrary quotient arrows. -/
theorem iterate_of_square {A D B : Q} (f : A ⟶ B ⨿ A) (g : D ⟶ B ⨿ D)
    {h : A.as ⟶ D.as} (hh : State h)
    (square : f ≫ coprod.map (𝟙 B) ((π).map h) = (π).map h ≫ g) :
    iterateChosen (Least Seed State) f = (π).map h ≫ iterateChosen (Least Seed State) g :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.StructuralUniformityClosure.iterate_of_square f g hh square

/-- Coverage is the remaining condition for uniformity of the inclusion of
all central, copy- and discard-preserving arrows. -/
theorem structuralUniformity_of_coverage
    (cover : ∀ {A D : Q} (h : A ⟶ D), StructuralValues.HomProperty (Least Seed State) h →
      ∃ h₀ : A.as ⟶ D.as, State h₀ ∧ (π).map h₀ = h) :
    StructuralValues.StructuralUniformity (Least Seed State) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.StructuralUniformityClosure.structuralUniformity_of_coverage cover

end Silmaril.Isotope.LambdaSSA.Region.Paper.Extension.Singleton.Uniformity
