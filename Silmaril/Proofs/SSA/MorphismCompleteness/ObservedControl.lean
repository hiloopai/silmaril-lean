module

public import Silmaril.Proofs.SSA.MorphismCompleteness.ObservedFix

/-! Invariance under the pinned control rules of Neel Krishnaswami. The induction
parallels Silmaril’s immediate-return argument for assertion flowcharts. -/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness.Counter.Proofs

open _root_.SSA Ref AssertionCompleteness
open scoped Conservativity.Uniformity

variable {Γ : Ctx sig} {l k : sig.LTy} {A B : sig.Ty}

private theorem pair_eta (r : RTm model (.prod A B :: Γ) l .reg)
    (v : Tm sig .pure Γ (.prod A B)) (γ : model.env Γ) :
    see (.letpair v (r.subst Subst.pair)) γ = see (r.subst₁ v) γ := by
  simp only [see, see_subst, Subst.pair, Model.substEnv_cons]
  rw [Model.substEnv_wk₂, Model.substEnv_id]
  simp only [Model.val.eq_5, Model.val.eq_1, Model.var.eq_1, Model.var.eq_2]

private theorem case_eta (v : Tm sig .pure Γ (.sum A B))
    (r : RTm model (.sum A B :: Γ) l .reg) (γ : model.env Γ) :
    see (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) γ =
      see (r.subst₁ v) γ := by
  simp only [see, see_one]
  cases model.val v γ <;>
    simp only [RTm.substTop, see_subst, Model.substEnv_cons, Model.val.eq_7,
      Model.val.eq_8, Model.val.eq_1, Model.var.eq_1] <;> rw [Model.substEnv_wk]

/-- The equational certificate constrains occurrence of the mark.
Its typing premises can use arbitrary equations. -/
def Same : Judg model (Grades.blind model) → Prop
  | .eqReg _ r s P => RegSame P r s
  | .eqLab _ t u M => LabSame M t u
  | _ => True

theorem preserves {j : Judg model (Grades.blind model)} {d : Der specs (Grades.blind model) j}
    (h : ControlEq d) : Same j := by
  induction h with
  | reflReg => exact fun _ _ => rfl
  | symmReg _ ih => exact fun γ p => (ih γ p).symm
  | transReg _ _ a b => exact fun γ p => (a γ p).trans (b γ p)
  | @conseqEq _ _ _ _ _ _ _ _ h _ ih => exact fun γ p => ih γ (h γ p)
  | narrowEq _ ih | effEq _ ih => exact ih
  | orEq _ _ a b => exact fun γ p => p.elim (a γ) (b γ)
  | exEq _ ih =>
    rintro γ ⟨x, p⟩
    have h := ih (γ, x) p
    rwa [see_wk, see_wk] at h
  | botEq => exact fun _ hp => hp.elim
  | frameEq _ ih => exact fun γ ⟨_, _, p, _⟩ => ih γ p
  | reflLab => exact fun _ _ _ => rfl
  | symmLab _ ih => exact fun γ x p => (ih γ x p).symm
  | transLab _ _ a b => exact fun γ x p => (a γ x p).trans (b γ x p)
  | @subEq _ _ _ _ _ _ _ _ _ h _ ih => exact fun γ x p => ih γ x (h.sound.1 γ x p)
  | narrowEqLab _ ih => exact ih
  | frameEqLab _ ih =>
    intro γ x hp
    rw [LTyR.at_star] at hp
    obtain ⟨_, _, p, _⟩ := hp
    exact ih γ x p
  | @effEqLab _ _ _ _ _ _ _ _ _ _ _ h _ ih =>
    intro γ x hp
    rw [← LTyR.at_eq_of_set_eq h] at hp
    exact ih γ x hp
  | congFst _ ih => exact fun γ x => ih γ (.inl x)
  | congSnd _ ih => exact fun γ x => ih γ (.inr x)
  | congPair _ _ a b =>
    rintro γ (x | y)
    · exact a γ x
    · exact b γ y
  | congLam _ ih => exact fun γ x => ih (γ, x)
  | @congFix _ _ _ _ _ _ _ _ _ _ _ _ dt _ _ a b =>
    exact cong_fix (eqLab_iff.mp (sound dt)).1 a b
  | @congSletLab _ _ _ _ _ _ _ _ _ _ _ _ ds _ _ a b =>
    intro γ x p
    simp only [see, ← b γ x p]
    exact Obs.bind_congr (fun y hy => a γ y (lab_post (eqLab_iff.mp (sound ds)).1 p hy))
  | @congApp _ _ _ _ _ _ _ _ v _ _ h _ ih =>
    intro γ p
    simp only [see, ← h γ]
    exact ih γ (model.val v γ) p
  | @congLet _ _ _ _ _ v _ _ _ h _ _ ih =>
    intro γ p
    simp only [see, ← h γ]
    exact ih (γ, model.val v γ) ⟨p, rfl⟩
  | @congLetpair _ _ _ _ _ _ v _ _ _ h _ _ ih =>
    intro γ p
    simp only [see, ← h γ]
    exact ih ((γ, (model.val v γ).1), (model.val v γ).2) ⟨p, rfl⟩
  | @congOp _ _ _ _ _ _ _ _ _ _ h _ _ ih =>
    rintro γ ⟨_, _, _, hf, _⟩
    simp only [see, ← h γ]
    exact Obs.bind_congr fun y _ => ih (γ, y) ⟨.unit, .unit, rfl, hf, trivial⟩
  | @congCase _ _ _ _ _ _ v _ _ _ _ _ h _ _ _ _ a b =>
    intro γ p
    simp only [see, ← h γ]
    cases hv : model.val v γ with
    | inl x => exact a (γ, x) ⟨p, hv⟩
    | inr x => exact b (γ, x) ⟨p, hv⟩
  | @congSletReg _ _ _ _ _ _ _ _ r _ _ dr _ _ a b =>
    intro γ p
    simp only [see, ← b γ p]
    exact Obs.bind_congr fun y hy => a γ y
      (post ((eqReg_iff.mp (sound dr)).1 γ) p (((correct r γ).exits y).mp hy))
  | andBeta1 | andBeta2 => exact fun _ _ _ => rfl
  | andEta => rintro γ (x | y) _ <;> rfl
  | topEta => exact fun _ x => x.elim
  | arrEta =>
    intro γ x _
    simp only [see, Model.val.eq_1, Model.var.eq_1]
    rw [see_wk]
  | stoupBetaLab => intro γ x _; rw [see_stoup]; rfl
  | arrBeta | letBeta => intro γ _; rw [see_one]; rfl
  | prodBeta => intro γ _; simp only [see, see_two, Model.val.eq_5]
  | prodEta => exact fun γ _ => pair_eta _ _ γ
  | sumBetaL => intro γ _; simp only [see, see_one, Model.val.eq_7]
  | sumBetaR => intro γ _; simp only [see, see_one, Model.val.eq_8]
  | sumEta => exact fun γ _ => case_eta _ _ γ
  | stoupBetaReg => intro γ _; rw [see_stoup]; rfl
  | @zeroEta _ _ _ _ _ _ _ _ u => exact fun γ => (model.val u γ).elim
  | @rewrite _ _ _ _ _ _ _ _ _ _ h =>
    intro γ p
    rw [see_one, see_one, h γ ⟨.unit, p⟩]
  | fixBeta => exact fun γ x _ => congrFun (beta γ _ _) x
  | fixNat => exact fun γ x _ => congrFun (natural γ _ _ _) x
  | fixDiag => exact fun γ x _ => congrFun (diagonal γ _ _) x
  | @fixUnique _ _ _ _ _ _ _ _ _ _ _ ρ e wf dt _ _ _ ih =>
    exact unique ρ e wf (ValidLab.typ (sound dt)) ih
  | @fixSim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g dt du dh _ _ ds _ ih =>
    exact sim g dt du dh (sound ds) ih

end Silmaril.SSA.MorphismCompleteness.Counter.Proofs
