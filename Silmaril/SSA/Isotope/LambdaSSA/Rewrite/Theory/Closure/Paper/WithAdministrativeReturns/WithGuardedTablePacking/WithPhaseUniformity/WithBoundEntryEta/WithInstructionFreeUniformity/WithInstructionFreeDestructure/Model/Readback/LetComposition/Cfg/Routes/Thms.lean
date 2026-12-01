module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Cfg.Routes.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Family.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgRoutes

/-! # Typing of the return-or-repeat targets -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition

universe u v

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

omit [HasTy Φ τ] in
/-- A constructor payload tagged at an ordered label is a constructor value of the packed sum. -/
theorem packedExitArg_branchValue {Δ : VCtx τ} {K : LCtx τ} {j : Nat} {A : τ} {a : Tm Φ}
    (hj : At K j A) (ha : Tm.BranchValue Δ a A) : Tm.BranchValue Δ (packedExitArg j a) (packedExitType K) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgRoutes.packedExitArg_branchValue hj ha

/-- The targets form a constructor-valued continuation family whenever the
capture is a constructor value of the record type under each payload. -/
theorem routed_valueFamily {Δ : VCtx τ} (K M : LCtx τ) {X : τ} {t : Tm Φ} {k : Nat} (hk : K.length = k)
    (ht : ∀ A, Tm.BranchValue (A :: Δ) t X) :
    LSubst.ValueFamily Δ (K ++ M) [Silmaril.coprod (packedExitType M) (Silmaril.product X (packedExitType K))]
      (routed t k) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgRoutes.routed_valueFamily K M hk ht

/-- Each target on the destructured record `[tag, X]`, capture at slot one. -/
theorem routedArm_typed (X : τ) (K M : LCtx τ) {k : Nat} (hk : K.length = k) (i : Fin (K ++ M).length) :
    ValueBranches [(K ++ M).get i, X] (routed (.var 1) k i : Region Φ)
      [Silmaril.coprod (packedExitType M) (Silmaril.product X (packedExitType K))] :=
  routed_valueFamily (Δ := [X]) K M hk (fun _ => .var (i := 1) rfl) (by simp [At])

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition
