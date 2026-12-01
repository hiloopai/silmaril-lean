module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseReturns.Distributor.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.UnaryReturn.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenInstructionFreeSeeds

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Paper.Extension.Singleton.ValueCoproducts
open Paper.Extension.Singleton.Uniformity
open CfgEta.TypeCategory (returnRegion_typed)
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)

set_option hygiene false in
local notation "S" => p.Eqv

private theorem caseReturns {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (h : Paper.WithCaseReturns.JoinedStep pe Γ r s L) :
    Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.Step pe Γ r s L :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl h)))))))

private theorem unaryReturns {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (h : Paper.UnaryReturn.Step Γ r s L) : Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.Step pe Γ r s L :=
  .inl (.inl (.inl (.inl (.inr h))))

theorem includeProjection {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (h : Paper.WithProjectionReturns.Step Γ r s L) : S Γ r s L := by
  cases h with
  | fst A B => exact p.of_joined (.extra (returnRegion_typed (Paper.WithProjectionReturns.fstTerm A B)).hasType
      (CfgEta.TypeCategory.productFstBranches A B).hasType (caseReturns (pe := pe) (Paper.WithCaseReturns.includeProjection pe (.fst A B))))
  | snd A B => exact p.of_joined (.extra (returnRegion_typed (Paper.WithProjectionReturns.sndTerm A B)).hasType
      (CfgEta.TypeCategory.productSndBranches A B).hasType (caseReturns (pe := pe) (Paper.WithCaseReturns.includeProjection pe (.snd A B))))

theorem includeUnary {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (h : Paper.UnaryReturn.Step Γ r s L) : S Γ r s L :=
  p.of_joined (.extra h.valueBranches.1.hasType h.valueBranches.2.hasType (unaryReturns (pe := pe) h))

private theorem instructionFree_pure {a : Tm Φ} (h : Paper.BoundSimulation.InstructionFree a) :
    Tm.Pure pe a := by
  induction h with
  | var => exact .var
  | unit => exact .unit
  | op he _ _ => exact Bool.noConfusion he
  | let₁ _ _ ha hb => exact .let₁ ha hb
  | let₂ _ _ ha hb => exact .let₂ ha hb
  | pair _ _ ha hb => exact .pair ha hb
  | inl _ ha => exact .inl ha
  | inr _ ha => exact .inr ha
  | case _ _ _ he ha hb => exact .case he ha hb
  | abort _ ha => exact .abort ha

section
local instance allInstructionsImpure : HasEff Φ Bool := ⟨fun _ => true⟩

theorem includeCase {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ}
    (h : Paper.WithCaseReturns.Step false Γ r s L) : S Γ r s L := by
  cases h with
  | split ha hb pa pb =>
    have h' := Paper.WithCaseReturns.Step.split ha hb (instructionFree_pure (pe := pe) pa) (instructionFree_pure (pe := pe) pb)
    refine p.of_joined (.extra ?_ ?_ (caseReturns (pe := pe) (.inr h')))
    · exact (returnRegion_typed (.case (.var (i := 0) rfl)
        (ha.rename (Ren.lift (Ren.wk _ _) _))
        (hb.rename (Ren.lift (Ren.wk _ _) _)))).hasType
    · exact (CfgEta.TypeCategory.caseValueBranches (returnRegion_typed ha) (returnRegion_typed hb)).hasType

end

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenInstructionFreeSeeds
