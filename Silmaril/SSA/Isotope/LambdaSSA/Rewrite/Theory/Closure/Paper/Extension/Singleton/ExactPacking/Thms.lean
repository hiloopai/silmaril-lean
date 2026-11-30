module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.ExactPacking.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Denotation.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Input.Categorical.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ExactPacking

/-! # Exact comparison at arbitrary typed interfaces -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.Extension.Singleton

open CategoryTheory CategoryTheory.Limits
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)
open scoped MonoidalCategory

universe u v u₁ u₂ v₁ v₂
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  (Seed : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop)
  {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}

/-- In an extension containing once-bound η, packing preserves and reflects
native equations at arbitrary exact inputs and ordered exits. -/
theorem packedBoundArrow_eq_iff
    (includeBound : ∀ {Δ : VCtx τ} {K : LCtx τ} {p q : Region Φ},
      WithBoundEntryEta.Step Δ p q K → Seed Δ p q K)
    (hr : HasType Γ r L) (hs : HasType Γ s L) :
    packedBoundArrow Seed hr = packedBoundArrow Seed hs ↔ Extension.Eqv Seed Γ r s L :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ExactPacking.packedBoundArrow_eq_iff Seed includeBound hr hs

variable {V : Type u₁} {C : Type u₂}
  [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
  (M : TypeModel τ V) [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M]
  (shared : ∀ X Y : V, ∃ h : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
    Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso h)
  (sound : SeedDenotes (Seed := Seed) J M)

/-- The quotient interpretation of the packed arrow agrees with native
denotation, transported along the input record and ordered exit isomorphisms. -/
theorem denoteFunctor_map_packedBoundArrow (hr : HasType Γ r L) :
    (denoteFunctor J M shared sound).map (packedBoundArrow Seed hr) =
      J.map (inputRecordIso M Γ).inv ≫ denoteRegion J M hr ≫ J.map (packLabel M L) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ExactPacking.denoteFunctor_map_packedBoundArrow Seed J M shared sound hr

set_option backward.isDefEq.respectTransparency false in
/-- Packed denotation equality in one model reflects and preserves native
denotation equality at the original exact interface. -/
theorem denoteFunctor_map_packedBoundArrow_eq_iff (hr : HasType Γ r L) (hs : HasType Γ s L) :
    (denoteFunctor J M shared sound).map (packedBoundArrow Seed hr) =
        (denoteFunctor J M shared sound).map (packedBoundArrow Seed hs) ↔
      denoteRegion J M hr = denoteRegion J M hs := by
  have : IsIso (J.map (packLabel M L)) := inferInstanceAs (IsIso (J.map (packLabelIso M L).hom))
  rw [denoteFunctor_map_packedBoundArrow, denoteFunctor_map_packedBoundArrow, cancel_epi, cancel_mono]

end Silmaril.Isotope.LambdaSSA.Region.Paper.Extension.Singleton
