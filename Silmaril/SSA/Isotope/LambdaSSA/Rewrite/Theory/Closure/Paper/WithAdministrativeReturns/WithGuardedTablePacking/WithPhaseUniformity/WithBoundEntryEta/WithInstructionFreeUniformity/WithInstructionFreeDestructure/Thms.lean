module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithProductDestructureReturns.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Thms

/-! # Soundness and exact packing for the added destructure-return seed -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

open CategoryTheory CategoryTheory.Limits
open Semantics.Categorical
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel duplicate_central_of_tensor_eqToIso)
open Paper.Extension.Singleton (SeedDenotes packedBoundArrow_eq_iff)
open Paper.Extension.Singleton.Uniformity (Closed closed instructionFree_value InstructionFreeReturn)

universe u v w m n x y
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)
  {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}

/-- The new seed has the same typed endpoints as the checked schematic
product-variable return equation. -/
theorem DestructureReturn.toProductReturn (h : DestructureReturn Γ r s L) :
    Paper.WithProductDestructureReturns.Step Γ r s L := by
  cases h with | unpack hb _ => exact .unpack hb

/-- The new seed can be used at every exactly typed instance. -/
theorem of_destructureReturn (h : DestructureReturn Γ r s L) : Eqv pe Γ r s L :=
  let ⟨hr, hs⟩ := h.toProductReturn.valueBranches
  closed.contextual (.extra hr.hasType hs.hasType (.inl (.inr h)))

/-- The previous least closure maps into this opt-in extension. -/
theorem of_instructionFreeUniformity (h : WithInstructionFreeUniformity.Eqv pe Γ r s L) :
    Eqv pe Γ r s L := by
  have c : Closed (Step (τ := τ) (Φ := Φ) pe) InstructionFreeReturn (Eqv pe) :=
    ⟨fun e => closed.contextual (e.mapSeed fun h => h.imp_left (presentation pe).includesJoined),
      closed.uniformity⟩
  exact h.le c

/-- Packing still reads back the exact native equation at any typed interface. -/
theorem pack_eq_iff (hr : HasType Γ r L) (hs : HasType Γ s L) :
    pack pe hr = pack pe hs ↔ Eqv pe Γ r s L :=
  (packedBoundArrow_eq_iff (Eqv (Φ := Φ) pe) (fun h => by cases h with
    | reentry R he hb =>
      exact of_instructionFreeUniformity pe (WithInstructionFreeUniformity.of_joined pe
        ((Paper.WithBoundEntryEta.reentry R he hb).mapSeed Or.inr))) hr hs).trans
    (Paper.Extension.Singleton.Uniformity.eqv_iff hr hs)

section Model

variable {V : Type m} {C : Type n} [Category.{x} V] [Category.{y} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
  (M : TypeModel τ V) [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M]
  (shared : ∀ X Y : V, ∃ h : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
    Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso h)

include shared in
/-- Shared tensor supplies central diagonals in every model used by
`Valid`, so the old product-return soundness theorem proves this seed. -/
theorem destructureSeedDenotes : SeedDenotes (Seed := DestructureReturn (τ := τ) (Φ := Φ)) J M :=
  fun h => Paper.WithProductDestructureReturns.step_denotes J M
    (fun E => by
      obtain ⟨hE, comparison⟩ := shared E E
      exact duplicate_central_of_tensor_eqToIso J E hE comparison)
    h.toProductReturn

end Model

/-- Seed soundness uses the unchanged advertised model quantifier. -/
theorem valid_of_destructureReturn (h : DestructureReturn Γ r s L)
    (hr : HasType Γ r L) (hs : HasType Γ s L) : Valid hr hs := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ shared
  obtain ⟨_, dr, ds⟩ := destructureSeedDenotes J M shared h hr hs
  exact (dr.eq_denote J M).symm.trans (ds.eq_denote J M)

/-- The enlarged least closure is sound for exactly the original `Valid` class. -/
theorem valid_of_eqv (h : Eqv pe Γ r s L)
    (hr : HasType Γ r L) (hs : HasType Γ s L) : Valid hr hs :=
  fun J _ _ M _ _ shared =>
    Paper.Extension.Singleton.Uniformity.sound J M shared
      (fun h => h.elim (WithBoundEntryEta.seedDenotes pe J M shared) (destructureSeedDenotes J M shared))
      (instructionFree_value J M shared) h hr hs

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure
