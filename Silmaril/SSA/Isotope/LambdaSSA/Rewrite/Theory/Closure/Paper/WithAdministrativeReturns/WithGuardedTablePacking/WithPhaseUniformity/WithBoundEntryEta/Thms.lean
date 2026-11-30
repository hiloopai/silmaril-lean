module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.ExactPacking.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.StructuralValues.Freyd.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Thms

/-! # Sound equations and exact singleton coordinates for the joined presentation -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta

open CategoryTheory CategoryTheory.Limits
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)
open Paper.Extension.Singleton (SeedDenotes packedBoundArrow_eq_iff)
open Paper.Extension.Singleton.StructuralValues (IncludesUnitEta)
open scoped MonoidalCategory

universe u v w u₁ u₂ v₁ v₂
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

/-- The joined presentation supplies the unit η required by the chosen
Cartesian value structures. -/
theorem includesUnitEta : IncludesUnitEta (Step (τ := τ) (Φ := Φ) pe) :=
  fun h => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (Paper.WithCaseReturns.includeUnit pe h))))))))

/-- The joined presentation retains the entire exact region equation when
turning arbitrary input contexts and ordered exits into singleton coordinates. -/
theorem pack_eq_iff {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (hr : HasType Γ r L) (hs : HasType Γ s L) :
    pack pe hr = pack pe hs ↔ Eqv pe Γ r s L :=
  packedBoundArrow_eq_iff (Step (Φ := Φ) pe) Or.inr hr hs

section Soundness

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C] [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
  (M : TypeModel τ V) [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M]
  (shared : ∀ X Y : V, ∃ h : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
    Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso h)

include shared in
/-- Both existing families validate their seeds at every exact endpoint. -/
theorem seedDenotes : SeedDenotes (Seed := Step (τ := τ) (Φ := Φ) pe) J M :=
  fun h hr hs => h.elim (fun h => WithPhaseUniformity.seedDenotes pe J M shared h hr hs)
    (fun h => Paper.WithBoundEntryEta.seedDenotes J M shared h hr hs)

end Soundness

/-- The joined equations are sound for the advertised locally small class. -/
theorem valid_of_eqv {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (h : Eqv pe Γ r s L) (hr : HasType Γ r L) (hs : HasType Γ s L) : Valid hr hs :=
  fun J _ _ M _ _ shared => h.sound J M shared (seedDenotes pe J M shared) hr hs

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta
