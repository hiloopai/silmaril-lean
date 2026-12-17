module

public import Silmaril.SSA.RestrictiveExits.Partial.Defs

/-! Unit abstraction and application in Krishnaswami's original threaded rules. -/

public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Partial.Arguments
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {L : LTyR (thr N).parts Γ l} {P : CAssn (thr N) Γ} {r s : Reg sig Γ l}
  {b : Bool} {μ : Mode} {φ ε δ : Fx}
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)

private theorem emb_suspend (r : Reg sig Γ l) :
    (suspend r).emb T = CTm.lam (A := .unit) (r.emb T).wk := by
  simp only [suspend, LTm.emb, LTm.wk, LTm.emb_ren, CTm.wk]

theorem suspend_type (d : D (.reg μ L (r.emb T) P ε)) :
    D (.lab μ L ((suspend r).emb T) (.arr .unit P.wk ε)) := by
  rw [emb_suspend]
  exact .lam μ (d.wk' ax_substClosed .unit)

private theorem call (d : D (.reg .part L (r.emb T) P ε)) :
    D (.eqReg b L (.app ((suspend r).emb T) .unit) (r.emb T) P) := by
  have t := CDer.app .part (ε := ε) (suspend_type d) .unit (Fx.le_refl _)
  have q : (r.wk.emb T).subst₁ (.unit (S := sig)) = r.emb T := by
    rw [CTm.subst₁, ← LTm.emb_subst, ← LTm.subst₁, LTm.subst₁_wk]
  exact q ▸ CDer.arrBeta (b := b) t (q.symm ▸ d)

theorem suspend_iff (d : D (.reg .part L (r.emb T) P ε)) (e : D (.reg .part L (s.emb T) P δ)) :
    D (.eqLab b L ((suspend r).emb T) ((suspend s).emb T) (.arr .unit P.wk φ)) ↔
    D (.eqReg b L (r.emb T) (s.emb T) P) := by
  constructor
  · intro h
    exact .transReg (.symmReg (call d)) (.transReg (.congApp h .unit) (call e))
  · intro h
    rw [emb_suspend, emb_suspend]
    exact .congLam φ (h.wk' ax_substClosed .unit)

theorem label_iff :
    LabelS8 N b ↔ Uniform.LoopS8 (specs N) (eff N) (ax N) b := by
  constructor
  · intro h
    apply Uniform.heap_common_grade.mp
    intro Γ l r s L P a d e
    exact (suspend_iff d e).mp (h (.lam_congr a.wk) (suspend_type d) (suspend_type e))
  · intro h Γ l k r s L K a d _
    exact Uniform.lift_of_loop h a (Allocating.heap_admits (u := r) d).choose_spec

end Silmaril.SSA.RestrictiveExits.Partial.Arguments
