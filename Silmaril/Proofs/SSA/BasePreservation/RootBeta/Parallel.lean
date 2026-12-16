module

public import Silmaril.Proofs.SSA.BasePreservation.RootBeta.Reverse

/-! Under parallel nodes, transport typings via tree identity and the
base parallel grade theorem. No equation congruence is used. -/

public section

namespace SSA.BasePreservation.RootBeta.Proofs

open Nom Ref SSA.Std BaseStructure SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {S : Specs (model N)} {Γ : Ctx sig}
  {A : sig.Ty} {l k k' : sig.LTy} {L : LTyR (model N) Γ l} {μ : Mode} {ε : Fx}

open Escape
variable {P : Assn (model N) Γ} {r s : RTm (model N) Γ l .reg} {Δ : Ctx sig}

theorem at_root (b : ValueStep r s) : Contract r s := by
  cases b with
  | value c _ => exact .reg c
  | arrow => exact .arrow _ _

theorem tree (h : InParallel r s) (γ : (model N).env Γ) : r.den γ = s.den γ := by
  induction h with
  | same => rfl
  | step b =>
    cases b with
    | arrow => exact RTm.den_app_lam _ _ _
    | value c _ =>
      cases c with
      | let_ => exact RTm.den_let_beta _ _ _
      | prod => exact RTm.den_pair_beta _ _ _ _
      | inl => exact RTm.den_case_inl _ _ _ _
      | inr => exact RTm.den_case_inr _ _ _ _
      | slet => exact RTm.den_slet_beta _ _ _
  | par _ _ _ ih ik it => simp only [RTm.den, ih, ik, it]

theorem substitute (h : InParallel r s) (σ : Subst Γ Δ) : InParallel (r.subst σ) (s.subst σ) := by
  induction h generalizing Δ with
  | same => exact .same _
  | step b =>
    apply InParallel.step
    cases b with
    | arrow => rw [subst_subst₁]; exact .arrow _ _
    | value c hv =>
      cases c with
      | let_ => rw [subst_subst₁]; exact .value (.let_ _ _) trivial
      | prod => rw [subst_subst₂]; exact .value (.prod _ _ _) trivial
      | inl => rw [subst_subst₁]; exact .value (.inl _ _ _) trivial
      | inr => rw [subst_subst₁]; exact .value (.inr _ _ _) trivial
      | slet => exact hv.elim
  | par _ _ _ ih ik it => exact .par (ih _) (ik _) (it _)

private theorem thread (h : InParallel r s) (hr : r.Thr) : s.Thr := by
  intro γ
  rw [← tree h γ]
  exact hr γ

private def Moves : Site.J N → Prop
  | .reg μ L r P ε => ∀ s, InParallel r s → Proven (.reg μ L s P ε)
  | _ => True

private theorem moves {j : Site.J N} (d : Proven j) : Moves j := by
  have orig := d
  induction d
  all_goals try exact trivial
  all_goals intro s b
  case conseq d h ih => exact .conseq (ih d s b) h
  case narrowReg d h ih => exact .narrowReg (ih d s b) h
  case subEffectReg d h ih => exact .subEffectReg (ih d s b) h
  case or d e ih ik => exact .or (ih d s b) (ik e s b)
  case exReg d ih =>
    refine .exReg (ih d _ ?_)
    rw [wk_eq_subst, wk_eq_subst]
    exact substitute b _
  case bot => exact .bot
  case frameReg d F ih => exact .frameReg (ih d s b) F
  case thenReg d δ ih => exact .thenReg (ih d s b) δ
  case roInv d hr G F δ ih => exact .roInv (ih d s b) hr G F δ
  case forgetReg d ih => exact .forgetReg (ih d s b)
  case eqEffectReg P _ _ _ _ d _ _ ih _ _ =>
    cases b with
    | same => exact orig
    | step a => exact (contract a orig).1
    | par x y t =>
      by_cases hp : ∃ γ w, w ∈ P.sat γ
      · rw [(Parallel.head_grade orig hp).2]
        exact .subEffectReg (ih d _ (.par x y t)) (Fx.le_none _)
      · exact .subEffectReg (.conseq .bot (fun γ w hw => hp ⟨γ, w, hw⟩)) (Fx.one_le _)
  all_goals cases b
  all_goals try exact orig
  case par.par dx dy tx ty dt ix iy it _ _ _ x y t =>
    exact .par (ix dx _ x) (iy dy _ y) (thread x tx) (thread y ty) (it dt _ t)
  all_goals rename_i a
  all_goals exact (contract a orig).1

theorem parallel (b : InParallel r s) (d : Proven (.reg μ L r P ε)) : Proven (.reg μ L s P ε) :=
  moves d _ b

open SSA.BasePreservation.RootBeta.Test

theorem beside (left : Bool) (i : Form) :
    let L := LTyR.arr (I := model N) .unit .top .one
    (redex N i).Thr ∧ (reduced N).Thr ∧
      Proven (.reg .part L (Parallel.beside left (reduced N)) .emp Fx.none) ∧
      ∀ m ε, ¬ Proven (.reg m L (Parallel.beside left (redex N i)) .emp ε) := by
  intro L
  have hw : (reduced N).Wf :=
    ⟨fun γ => (Expansion.Value.functional_iff _ γ).mpr (by simp [Model.val]), trivial⟩
  have ht := hw.thr localAct
  have hu : (redex N i).Thr := by
    intro γ
    rw [tree (.step (step i)) γ]
    exact ht γ
  refine ⟨hu, ht, (Parallel.beside_iff left ht).mpr (.subEffectReg (.forgetReg total) (Fx.le_none _)), ?_⟩
  exact fun m ε h => no_typing i m L .emp ⟨(), emp, rfl⟩ ε (Parallel.project left h)

end SSA.BasePreservation.RootBeta.Proofs
