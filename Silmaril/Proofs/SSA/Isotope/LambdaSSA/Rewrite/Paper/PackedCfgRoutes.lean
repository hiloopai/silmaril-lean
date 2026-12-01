module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Cfg.Routes.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Family.Defs

/-! # Typing of the return-or-repeat targets of ordered CFG exits -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgRoutes

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition (routed)

universe u v

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

omit [HasTy Φ τ] in
theorem packedExitArg_branchValue {Δ : VCtx τ} {K : LCtx τ} {j : Nat} {A : τ} {a : Tm Φ}
    (hj : At K j A) (ha : Tm.BranchValue Δ a A) : Tm.BranchValue Δ (packedExitArg j a) (packedExitType K) := by
  induction K generalizing j with
  | nil => simp [At] at hj
  | cons E K ih =>
    cases j with
    | zero => cases Option.some.inj hj; exact .inl ha
    | succ j => exact .inr (ih hj)

theorem routed_valueFamily {Δ : VCtx τ} (K M : LCtx τ) {X : τ} {t : Tm Φ} {k : Nat} (hk : K.length = k)
    (ht : ∀ A, Tm.BranchValue (A :: Δ) t X) :
    LSubst.ValueFamily Δ (K ++ M) [Silmaril.coprod (packedExitType M) (Silmaril.product X (packedExitType K))]
      (routed t k) := by
  subst hk
  intro j A hj
  unfold routed
  split
  · next h =>
    exact .br (ℓ := 0) rfl (.inr (.pair (ht A)
      (packedExitArg_branchValue ((List.getElem?_append_left h).symm.trans hj) (.var (i := 0) rfl))))
  · next h =>
    exact .br (ℓ := 0) rfl (.inl (packedExitArg_branchValue
      ((List.getElem?_append_right (Nat.le_of_not_lt h)).symm.trans hj) (.var (i := 0) rfl)))

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgRoutes
