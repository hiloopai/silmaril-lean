module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.ExactPacking.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithProjectionReturnsAndUnitEta.InputPacking.Denotation.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Denotation.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.JoinedInputPacking

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ExactPacking

open CategoryTheory CategoryTheory.Limits
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.Extension.Singleton
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithProjectionReturnsAndUnitEta.InputPacking
  (denote_packedRegion packedRegionEquiv_apply)
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)
open scoped MonoidalCategory

universe u v u₁ u₂ v₁ v₂
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  (Seed : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop)
  {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}

theorem packedBoundArrow_eq_iff
    (includeBound : ∀ {Δ : VCtx τ} {K : LCtx τ} {p q : Region Φ},
      Paper.WithBoundEntryEta.Step Δ p q K → Seed Δ p q K)
    (hr : HasType Γ r L) (hs : HasType Γ s L) :
    packedBoundArrow Seed hr = packedBoundArrow Seed hs ↔ Paper.Extension.Eqv Seed Γ r s L := by
  unfold packedBoundArrow
  rw [ofRegion_packExits_eq_iff Seed hr.bindBranchArguments.packInputsDestructure
    hs.bindBranchArguments.packInputsDestructure]
  have bindR := (Paper.WithBoundEntryEta.bindBranchArguments_eqv hr).mapSeed includeBound
  have bindS := (Paper.WithBoundEntryEta.bindBranchArguments_eqv hs).mapSeed includeBound
  constructor
  · intro eq
    exact bindR.trans ((JoinedInputPacking.unpack_pack hr.bindBranchArguments.hasType).symm.trans
      ((JoinedInputPacking.unpack_congr eq).trans
        ((JoinedInputPacking.unpack_pack hs.bindBranchArguments.hasType).trans bindS.symm)))
  · intro eq
    exact JoinedInputPacking.pack_congr (bindR.symm.trans (eq.trans bindS))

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

set_option backward.isDefEq.respectTransparency false in
theorem denoteFunctor_map_packedBoundArrow (hr : HasType Γ r L) :
    (denoteFunctor J M shared sound).map (packedBoundArrow Seed hr) =
      J.map (inputRecordIso M Γ).inv ≫ denoteRegion J M hr ≫ J.map (packLabel M L) := by
  have packed := denote_packedRegion J M shared hr.bindBranchArguments
  rw [packedRegionEquiv_apply] at packed
  rw [← denoteRegion_bindBranchArguments J M (FreydCategory.CentralUnit.unit_central (J := J)) hr] at packed
  rw [packedBoundArrow, denoteFunctor_map_ofRegion]
  exact (Paper.TypeCategory.denoteArrow_ofRegion J M shared _).symm.trans packed

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ExactPacking
