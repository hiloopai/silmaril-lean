module

public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Laws
public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Feedback

/-! Joint induction on original typings and inner equations, adapting `Cycles.Rules`.
The read-only part of the invariant is essential for `eqEffectReg` and `eqEffectLab`. -/

@[expose] public section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

theorem rules {j : CJudg T (eff 𝔸)} (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j) : Holds j := by
  induction d with
  | stoup => exact fun _ _ _ _ h => stoup h
  | fst _ _ ih => exact fun γ z x s h => ih γ z (.inl x) s (by rw [land_prod]; exact h)
  | snd _ _ ih => exact fun γ z x s h => ih γ z (.inr x) s (by rw [land_prod]; exact h)
  | pair _ _ _ ih ik =>
    intro γ z x s h
    rw [land_prod] at h
    cases x <;> first | exact ih _ _ _ _ h | exact ik _ _ _ _ h
  | top => exact fun _ _ x => x.elim
  | lam _ _ ih => exact fun γ z x s h => (ih (γ, x.1) z x.2 s (h.2.push h.1)).drop
  | fix _ _ ih ik => exact fix_type ih ik
  | fixTotal _ _ wf _ _ ih ik => exact fix_total wf ih ik
  | sletLab _ _ _ ih ik => exact fun γ z x s h => Valid.bind (ik γ z x s h) (ih γ z)
  | sletReg _ _ _ ih ik => exact fun γ z n s h => Valid.bind (ik γ z n s h) (ih γ z)
  | forgetLab _ ih => exact fun γ z x s h => Good.mono (ih γ z x s h) False.elim id (fun _ _ => id) (fun _ _ => id)
  | forgetReg _ ih => exact fun γ z n s h => Good.mono (ih γ z n s h) False.elim id (fun _ _ => id) (fun _ _ => id)
  | subLab _ _ i ih => exact fun γ z x s h => (ih γ z x s (arrive.sub h i)).down (i.sound.2 (reply x)).1
  | narrowLab _ _ i ih => exact fun γ z x s h => (ih γ z x s h).narrow i
  | narrowReg _ _ i ih => exact fun γ z n s h => (ih γ z n s h).narrow i
  | meet _ _ _ ih ik =>
    rintro γ z x s ⟨a, h⟩
    rw [LTyR.at_meet] at h
    rw [promise, LTyR.fx_meet]
    exact h.or.elim (fun j => (ih γ z x s ⟨a, j⟩).down And.left) (fun j => (ik γ z x s ⟨a, j⟩).down And.right)
  | frameLab _ _ _ ih =>
    intro γ z x s h
    obtain ⟨u, i, a⟩ := arrive.unframe h
    rw [promise, LTyR.fx_star]
    exact (ih γ u x s a).frame i
  | frameReg _ _ _ ih =>
    intro γ z n s h
    obtain ⟨u, i, a⟩ := h.unframe
    exact (ih γ u n s a).frame i
  | exLab _ _ ih =>
    intro γ z x s h
    obtain ⟨a, m⟩ := arrive.ex h
    rw [promise, LTyR.fx_ex, ← test_wk _ γ a]
    exact (ih (γ, a) z x s m).drop
  | exReg _ _ ih =>
    intro γ z n s h
    obtain ⟨a, m⟩ := h.ex
    rw [← test_wk _ γ a]
    exact (ih (γ, a) z n s m).drop
  | app _ _ v i ih => exact fun γ z n s h => (ih γ z (_, n) s h.jump).down i.1
  | let_ _ _ ih => exact fun _ z n s h => (ih _ z n s (h.bindVal _)).drop
  | letpair _ _ ih => exact fun _ z n s h => (ih _ z n s (h.pair _)).drop.drop
  | @case _ _ _ _ _ _ _ v _ _ _ _ _ _ ih ik =>
    intro γ z n s h
    simp only [test]
    cases e : (I).val v γ with
    | inl x => exact (ih _ z n s (h.left e)).drop.down And.left
    | inr x => exact (ik _ z n s (h.right e)).drop.down And.right
  | abort _ v => exact fun γ => ((I).val v γ).elim
  | conseq _ _ i ih => exact fun γ z n s h => ih γ z n s (h.map (i γ))
  | or _ _ _ ih ik => exact fun γ z n s h => h.or.elim (ih γ z n s) (ik γ z n s)
  | bot => exact fun _ _ _ _ h => h.bot.elim
  | op _ v e _ ih =>
    intro γ z n s h
    simp only [test]
    exact prefix_type (π := id) (action v e h) update_ro ih
  | opFresh _ v e f _ ih =>
    intro γ z n s h
    simp only [test]
    exact prefix_type (π := id) (actionFresh v e f h) update_ro ih
  | inhale _ ih =>
    intro γ z n s h
    simp only [test]
    exact prefix_type (retain forget_add (inhale h False.elim)) False.elim ih
  | inhaleTotal k _ ih =>
    intro γ z n s h
    simp only [test]
    exact prefix_type (retain forget_add (inhale h (fun _ => k))) False.elim ih
  | exhale _ _ i _ ih =>
    intro γ z n s h
    simp only [test]
    exact prefix_type (retain forget_remove (exhale h (i γ))) False.elim ih
  | observe _ _ i _ ih =>
    intro γ z n s h
    simp only [test]
    exact prefix_type (π := id) (observe h (i γ)) (fun _ _ => rfl) ih
  | new _ _ ih =>
    intro γ z n s h
    simp only [test]
    exact prefix_type (π := id) (new h) False.elim ih
  | fork | forkTotal | join | joinTotal | detach | newlock | acquire | acquire1 | release | destroy =>
    exact fun _ _ _ _ _ => stopped.down And.left
  | subEffectReg _ _ i ih => exact fun γ z n s h => (ih γ z n s h).down i.1
  | thenReg _ _ δ ih => exact fun γ z n s h => (ih γ z n s h).then_ δ
  | thenLab _ _ δ ih =>
    intro γ z x s h
    rw [land, arrive, LTyR.at_seq] at h
    rw [promise, LTyR.fx_seq_apply]
    exact (ih γ z x s h).then_ δ
  | roInv _ _ ro _ _ δ ih =>
    intro γ z n s h
    obtain ⟨u, i, a⟩ := h.unframe
    have h := (ih γ u n s (a.map (fun _ => And.left))).inv ro (a.map (fun _ => And.right))
    exact (h.frame i).then_ δ
  | eqEffectReg _ _ _ _ ih he ik =>
    exact fun γ z n s h => (ih γ z n s h).transfer (fun t i => (he rfl γ z n t (h.up i)).2) (ik γ z n s h)
  | eqEffectLab _ _ e _ _ ih he ik =>
    exact fun γ z x s h => (ih γ z x s (arrive.cast h e.symm)).transfer
      (fun t i => (he rfl γ z x t (arrive.up h i)).2) (ik γ z x s h)
  | reflReg _ ih => exact fun _ γ z n s h => (ih γ z n s h).equal rfl
  | reflLab _ ih => exact fun _ γ z x s h => (ih γ z x s h).equal rfl
  | symmReg _ ih => exact fun b γ z n s h => (ih b γ z n s h).symm
  | symmLab _ ih => exact fun b γ z x s h => (ih b γ z x s h).symm
  | transReg _ _ ih ik => exact fun b γ z n s h => (ih b γ z n s h).trans (ik b γ z n s h)
  | transLab _ _ ih ik => exact fun b γ z x s h => (ih b γ z x s h).trans (ik b γ z x s h)
  | eqConseq _ i ih => exact fun b γ z n s h => ih b γ z n s (h.map (i γ))
  | eqNarrowReg _ i ih => exact fun b γ z n s h => (ih b γ z n s h).map (fun _ _ a => arrive.sub a i)
  | eqOr _ _ ih ik => exact fun b γ z n s h => h.or.elim (ih b γ z n s) (ik b γ z n s)
  | eqEx _ ih =>
    intro b γ z n s h
    obtain ⟨a, m⟩ := h.ex
    have k := (ih b (γ, a) z n s m).drop
    rwa [test_wk, test_wk] at k
  | eqBot => exact fun _ _ _ _ _ h => h.bot.elim
  | eqFrameReg _ _ ih =>
    intro b γ z n s h
    obtain ⟨u, i, m⟩ := h.unframe
    exact (ih b γ u n s m).map (fun _ _ => i.restore)
  | effReg _ e ih => exact fun b γ z n s h => (ih b γ z n s h).map (fun _ _ a => arrive.cast a e)
  | eqSubLab _ i ih => exact fun b γ z x s h => ih b γ z x s (arrive.sub h i)
  | eqNarrowLab _ i ih => exact fun b γ z x s h => (ih b γ z x s h).map (fun _ _ a => arrive.sub a i)
  | eqFrameLab _ _ ih =>
    intro b γ z x s h
    obtain ⟨u, i, m⟩ := arrive.unframe h
    exact (ih b γ u x s m).map (fun _ _ => i.restore)
  | effLab _ e f ih => exact fun b γ z x s h => (ih b γ z x s (h.cast f.symm)).map (fun _ _ a => arrive.cast a e)
  | congFst _ ih => exact fun b γ z x s h => ih b γ z (.inl x) s (by rw [land_prod]; exact h)
  | congSnd _ ih => exact fun b γ z x s h => ih b γ z (.inr x) s (by rw [land_prod]; exact h)
  | congPair _ _ ih ik =>
    intro b γ z x s h
    rw [land_prod] at h
    cases x <;> first | exact ih b _ _ _ _ h | exact ik b _ _ _ _ h
  | congLam _ _ ih => exact fun b γ z x s h => (ih b (γ, x.1) z x.2 s (h.2.push h.1)).drop
  | congFix _ _ ih ik => exact fix_equal ih ik
  | congSletLab _ _ ih ik => exact fun b γ z x s h => (ik b γ z x s h).bind (ih b γ z)
  | congSletReg _ _ ih ik => exact fun b γ z n s h => (ik b γ z n s h).bind (ih b γ z)
  | congApp _ _ ih => exact fun b γ z n s h => ih b γ z (_, n) s h.jump
  | congLet _ ih => exact fun b _ z n s h => (ih b _ z n s (h.bindVal _)).drop
  | congLetpair _ ih => exact fun b _ z n s h => (ih b _ z n s (h.pair _)).drop.drop
  | @congCase _ _ _ _ _ _ _ v _ _ _ _ _ _ ih ik =>
    intro b γ z n s h
    simp only [test]
    cases e : (I).val v γ with
    | inl x => exact (ih b _ z n s (h.left e)).drop
    | inr x => exact (ik b _ z n s (h.right e)).drop
  | congOp v e _ ih =>
    intro b γ z n s h
    simp only [test]
    exact prefix_eq (π := id) (action (a := False) v e h) (fun _ => ih b)
  | congOpFresh v e f _ ih =>
    intro b γ z n s h
    simp only [test]
    exact prefix_eq (π := id) (actionFresh (a := False) v e f h) (fun _ => ih b)
  | andBeta1 _ _ ih _ | andBeta2 _ _ ih _ => exact fun _ γ w a s ha => (ih γ w a s ha).equal rfl
  | andEta _ _ ih _ =>
    exact fun _ γ w a s ha => (ih γ w a s ha).equal (by cases a <;> rfl)
  | topEta => exact fun _ _ _ a => a.elim
  | arrEta _ _ ih _ =>
    exact fun _ γ w a s ha => (ih γ w a s ha).equal (by simp only [test, Model.val]; rw [test_wk]; rfl)
  | stoupBetaLab _ _ ih _ =>
    exact fun _ γ w a s ha => (ih γ w a s ha).equal (by rw [test_ssubst]; rfl)
  | stoupBetaReg _ _ ih _ =>
    exact fun _ γ w n s ha => (ih γ w n s ha).equal (by rw [test_ssubst]; rfl)
  | arrBeta _ _ ih _ | letBeta _ _ ih _ | sumBetaL _ _ ih _ | sumBetaR _ _ ih _ =>
    exact fun _ γ w n s ha => (ih γ w n s ha).equal (by rw [test_one]; first | rfl | simp [test, Model.val])
  | prodBeta _ _ ih _ =>
    intro _ γ w n s ha
    refine (ih γ w n s ha).equal ?_
    rw [CTm.subst₂, test_subst, (I).substEnv_cons, (I).substEnv_cons, (I).substEnv_id]
    simp [test, Model.val]
  | prodEta _ _ ih _ =>
    intro _ γ w n s ha
    refine (ih γ w n s ha).equal ?_
    simp only [test, test_subst]
    rw [Subst.pair, (I).substEnv_cons, (I).substEnv_wk₂]
    simp [Model.val, Model.substEnv_cons, Model.substEnv_id]
    rfl
  | @sumEta _ _ _ _ _ _ _ _ _ v _ _ _ ih _ =>
    intro _ γ w n s ha
    refine (ih γ w n s ha).equal ?_
    simp only [test, test_one]
    cases (I).val v γ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      rw [CTm.substTop, test_subst, (I).substEnv_cons, (I).substEnv_wk] <;> simp [Model.val] <;> rfl
  | zeroEta v => exact fun _ γ => ((I).val v γ).elim
  | rewrite _ e _ _ ih _ =>
    intro _ γ z n s h
    obtain ⟨w, m, _⟩ := h.2.2
    exact (ih γ z n s h).equal (by rw [test_one, test_one, e γ ⟨w, m⟩])
  | fixBeta _ _ ih _ =>
    intro _ γ z x s h
    refine (ih γ z x s h).equal ?_
    simp only [test_ssubst, test]
    exact congrFun (unroll ..) s
  | fixNat _ _ ih _ => exact fun _ γ z x s h => (ih γ z x s h).equal (congrFun (test_nat ..) s)
  | fixDiag _ _ ih _ => exact fun _ γ z x s h => (ih γ z x s h).equal (congrFun (test_diag ..) s)
  | fixUnique _ _ wf _ _ _ _ ih ik => exact fix_unique wf ih ik
  | congInhale _ ih =>
    intro b γ z n s h
    simp only [test]
    exact prefix_eq (retain forget_add (inhale (a := False) h False.elim)) (fun _ => ih b)
  | congExhale _ i _ ih =>
    intro b γ z n s h
    simp only [test]
    exact prefix_eq (retain forget_remove (exhale (a := False) h (i γ))) (fun _ => ih b)
  | congObserve _ i _ ih =>
    intro b γ z n s h
    simp only [test]
    exact prefix_eq (π := id) (observe (a := False) h (i γ)) (fun _ => ih b)
  | congNew _ ih =>
    intro b γ z n s h
    simp only [test]
    exact prefix_eq (π := id) (new (a := False) h) (fun _ => ih b)
  | ghostAssnInhale _ e _ ih | ghostAssnExhale _ e _ ih | ghostAssnObserve _ e _ ih =>
    intro _ γ z n s h
    exact (ih γ z n s h).equal (by rw [Assn.ext e])
  | congFork | congJoin | congDetach | congNewlock | congAcquire | congRelease | congDestroy =>
    exact fun _ _ _ _ _ _ => ⟨fun _ _ _ => False.elim, rfl⟩
  | law t _ dr _ ht hr _ =>
    have v := CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid
      (teqEq 𝔸) sat_teqEq_inner keepsEff_teqEq dr
    exact laws t ht v.1 hr

end SSA.HeapTest.Depth
