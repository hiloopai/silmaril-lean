module

public import Silmaril.SSA.BasePreservation.Parallel.Defs

/-! A test for derivability in Neel Krishnaswami's base calculus. Adapt
the all-rules induction used for allocation by `BaseStructure.Weakening`. -/

@[expose] public section

namespace SSA.BasePreservation.Parallel.Proofs
open Ref Nom SSA.Std BaseStructure Escape Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy}
  {A B : sig.Ty}

variable {Δ : Ctx sig} (z : Test)

private theorem bound_subst (r : RTm (model N) Γ l p) (σ : Subst Γ Δ) :
    bound (r.subst σ) = bound r := by cases r <;> rfl

private theorem select_subst (r : RTm (model N) Γ (.arr A) .reg)
    (s : RTm (model N) Γ (.arr B) .reg) (σ : Subst Γ Δ) :
    z.select (r.subst σ) (s.subst σ) = z.select r s := by
  cases z <;> simp [Test.select, bound_subst]

theorem cut_subst (r : RTm (model N) Γ l p) (σ : Subst Γ Δ) :
    cut z (r.subst σ) = (cut z r).subst σ := by
  induction r generalizing Δ
  case par r s t _ _ ih =>
    simp only [cut, RTm.subst, select_subst]
    split
    · simp [stuck, RTm.subst, Assn.substS_bot, Tm.subst, Subst.lift]
    · simp only [RTm.subst, ih]
  all_goals simp only [cut, RTm.subst, *]

private theorem cut_ren (r : RTm (model N) Γ l p) (ρ : Ren Γ Δ) :
    cut z (r.ren ρ) = (cut z r).ren ρ := by
  rw [← subst_ofRen, ← subst_ofRen, cut_subst]

private theorem cut_wk (r : RTm (model N) Γ l p) :
    cut z (r.wk (A := A)) = (cut z r).wk :=
  cut_ren z r Ren.wk

theorem cut_ssubst (r : RTm (model N) Γ l p) (u : RTm (model N) Γ k (.lab l)) :
    cut z (r.ssubst u) = (cut z r).ssubst (cut z u) := by
  induction r generalizing k
  case par r s t _ _ ih =>
    simp only [cut, RTm.ssubst]
    split
    · rfl
    · simp only [RTm.ssubst, ih, cut_wk]
  all_goals simp only [cut, RTm.ssubst, cut_wk, *]

private theorem stuck_part (L : LTyR (model N) Γ l) (P : Assn (model N) Γ) :
    Proven (.reg .part L (stuck N Γ l) P Fx.none) :=
  .subEffectReg (.inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.one) (.abort (.var .z))) (Fx.le_none _)

set_option maxHeartbeats 3600000 in
theorem test_der {j : Site.J N} (d : Proven j) : Proven (z.judgment j) := by
  induction d with
  | ax _ _ h => exact h.elim
  | par h₁ h₂ t₁ t₂ _ _ _ ih =>
    simp only [Test.judgment, cut]
    split
    · exact .subEffectReg (stuck_part _ _) ⟨And.left, And.left, And.left⟩
    · exact .par h₁ h₂ t₁ t₂ ih
  | _ =>
    simp only [Test.judgment, RTm.havoc, RTm.choice, RTm.subst₁, RTm.subst₂, RTm.substTop,
      cut, cut_ssubst, cut_ren, cut_subst] at *
    rule_by_tag SSA.Ref.Der <;> assumption

end SSA.BasePreservation.Parallel.Proofs
