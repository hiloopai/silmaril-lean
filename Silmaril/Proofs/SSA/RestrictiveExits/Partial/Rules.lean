module

public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Laws
public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Fix

/-! Simultaneous typing and equation induction. Adapts Cycles/Rules for lock reserves. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

theorem rules {j : CJudg T (eff 𝔸)} (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j) : Holds j := by
  induction d with
  | stoup => exact fun _ _ _ _ h => stoup h
  | fst _ _ ih => exact fun γ z x s h => ih γ z (.inl x) s (by rw [arrive_prod]; exact h)
  | snd _ _ ih => exact fun γ z x s h => ih γ z (.inr x) s (by rw [arrive_prod]; exact h)
  | pair _ _ _ ih ik =>
    intro γ z x s h
    rw [arrive_prod] at h
    cases x <;> first | exact ih _ _ _ _ h | exact ik _ _ _ _ h
  | top => exact fun _ _ x => x.elim
  | lam _ _ ih => exact fun γ z x s h => (ih (γ, x) z s (h.2.push h.1)).drop
  | fix _ _ ih ik => exact fix_type ih ik
  | fixTotal _ _ wf _ _ ih ik => exact fix_total wf ih ik
  | sletLab _ _ _ ih ik => exact fun γ z x s h => Good.seq (ik γ z x s h) (ih γ z)
  | sletReg _ _ _ ih ik => exact fun γ z s h => Good.seq (ik γ z s h) (ih γ z)
  | forgetLab _ ih => exact fun γ z x s h => Good.mono (ih γ z x s h) False.elim id (fun _ _ => id) (fun _ _ => id)
  | forgetReg _ ih => exact fun γ z s h => Good.mono (ih γ z s h) False.elim id (fun _ _ => id) (fun _ _ => id)
  | subLab _ _ i ih => exact fun γ z x s h => (ih γ z x s (h.sub i)).down (i.sound.2 x).1
  | narrowLab _ _ i ih => exact fun γ z x s h => (ih γ z x s h).narrow i
  | narrowReg _ _ i ih => exact fun γ z s h => (ih γ z s h).narrow i
  | meet _ _ _ ih ik =>
    rintro γ z x s ⟨a, h⟩
    rw [LTyR.at_meet] at h
    rw [promise, LTyR.fx_meet]
    exact h.or.elim (fun j => (ih γ z x s ⟨a, j⟩).down And.left) (fun j => (ik γ z x s ⟨a, j⟩).down And.right)
  | frameLab _ _ _ ih =>
    intro γ z x s h
    obtain ⟨u, i, a⟩ := h.unframe
    rw [promise, LTyR.fx_star]
    exact (ih γ u x s a).frame i
  | frameReg _ _ _ ih =>
    intro γ z s h
    obtain ⟨u, i, a⟩ := h.unframe
    exact (ih γ u s a).frame i
  | exLab _ _ ih =>
    intro γ z x s h
    obtain ⟨a, m⟩ := h.ex
    rw [promise, LTyR.fx_ex, ← test_wk _ γ a]
    exact (ih (γ, a) z x s m).drop
  | exReg _ _ ih =>
    intro γ z s h
    obtain ⟨a, m⟩ := h.ex
    rw [← test_wk _ γ a]
    exact (ih (γ, a) z s m).drop
  | app _ _ v i ih => exact fun γ z s h => (ih γ z _ s h.jump).down i.1
  | let_ _ _ ih => exact fun _ z s h => (ih _ z s (h.bindVal _)).drop
  | letpair _ _ ih => exact fun _ z s h => (ih _ z s (h.pair _)).drop.drop
  | @case _ _ _ _ _ _ _ v _ _ _ _ _ _ ih ik =>
    intro γ z s h
    simp only [test]
    cases e : (I).val v γ with
    | inl x => exact (ih _ z s (h.left e)).drop.down And.left
    | inr x => exact (ik _ z s (h.right e)).drop.down And.right
  | abort _ v => exact fun γ => ((I).val v γ).elim
  | conseq _ _ i ih => exact fun γ z s h => ih γ z s (h.map (i γ))
  | or _ _ _ ih ik => exact fun γ z s h => h.or.elim (ih γ z s) (ik γ z s)
  | bot => exact fun _ _ _ h => h.bot.elim
  | op _ v e _ ih => exact fun _ _ _ h => (action v e h).then_ ih
  | opFresh _ v e f _ ih => exact fun _ _ _ h => (actionFresh v e f h).then_ ih
  | inhale _ ih => exact fun _ _ _ h => (inhale h False.elim).then_ ih
  | inhaleTotal k _ ih => exact fun _ _ _ h => (inhale h (fun _ => k)).then_ ih
  | exhale _ _ i _ ih => exact fun γ _ _ h => (exhale h (i γ)).then_ ih
  | observe _ _ i _ ih => exact fun γ _ _ h => (observe h (i γ)).then_ ih
  | new _ _ ih => exact fun _ _ _ h => (new h).then_ ih
  | fork | forkTotal | join | joinTotal | detach | acquire | acquire1 | release =>
    exact fun _ _ _ _ => stopped.down And.left
  | newlock _ _ _ _ ih => exact fun _ _ _ h => (newlock h).then_ ih
  | destroy _ _ ih => exact fun γ z s h => (ih γ z s (destroy h)).down And.right
  | subEffectReg _ _ i ih => exact fun γ z s h => (ih γ z s h).down i.1
  | thenReg _ _ δ ih => exact fun γ z s h => (ih γ z s h).then_ δ
  | thenLab _ _ δ ih =>
    intro γ z x s h
    rw [arrive, LTyR.at_seq] at h
    rw [promise, LTyR.fx_seq_apply]
    exact (ih γ z x s h).then_ δ
  | roInv μ t ro _ _ δ _ =>
    intro γ z s h
    obtain ⟨u, i, w, j, a⟩ := h.unframe
    have v := HeapTest.rules t γ w s (a.map (fun _ => And.left))
    exact ((readonly j (v.inv ro (a.map (fun _ => And.right))) ro).frame i).then_ δ
  | eqEffectReg _ _ _ _ ih he ik =>
    exact fun γ z s h => (ih γ z s h).transfer (fun t i => (he rfl γ z t (h.up i)).2) (ik γ z s h)
  | eqEffectLab _ _ e _ _ ih he ik =>
    exact fun γ z x s h => (ih γ z x s (h.cast e.symm)).transfer
      (fun t i => (he rfl γ z x t (h.up i)).2) (ik γ z x s h)
  | reflReg _ ih => exact fun _ γ z s h => (ih γ z s h).equal rfl
  | reflLab _ ih => exact fun _ γ z x s h => (ih γ z x s h).equal rfl
  | symmReg _ ih => exact fun b γ z s h => (ih b γ z s h).symm
  | symmLab _ ih => exact fun b γ z x s h => (ih b γ z x s h).symm
  | transReg _ _ ih ik => exact fun b γ z s h => (ih b γ z s h).trans (ik b γ z s h)
  | transLab _ _ ih ik => exact fun b γ z x s h => (ih b γ z x s h).trans (ik b γ z x s h)
  | eqConseq _ i ih => exact fun b γ z s h => ih b γ z s (h.map (i γ))
  | eqNarrowReg _ i ih => exact fun b γ z s h => (ih b γ z s h).map (fun _ _ a => a.sub i)
  | eqOr _ _ ih ik => exact fun b γ z s h => h.or.elim (ih b γ z s) (ik b γ z s)
  | eqEx _ ih =>
    intro b γ z s h
    obtain ⟨a, m⟩ := h.ex
    have k := (ih b (γ, a) z s m).drop
    rwa [test_wk, test_wk] at k
  | eqBot => exact fun _ _ _ _ h => h.bot.elim
  | eqFrameReg _ _ ih =>
    intro b γ z s h
    obtain ⟨u, i, m⟩ := h.unframe
    exact (ih b γ u s m).map (fun _ _ => i.restore)
  | effReg _ e ih => exact fun b γ z s h => (ih b γ z s h).map (fun _ _ a => a.cast e)
  | eqSubLab _ i ih => exact fun b γ z x s h => ih b γ z x s (h.sub i)
  | eqNarrowLab _ i ih => exact fun b γ z x s h => (ih b γ z x s h).map (fun _ _ a => a.sub i)
  | eqFrameLab _ _ ih =>
    intro b γ z x s h
    obtain ⟨u, i, m⟩ := h.unframe
    exact (ih b γ u x s m).map (fun _ _ => i.restore)
  | effLab _ e f ih => exact fun b γ z x s h => (ih b γ z x s (h.cast f.symm)).map (fun _ _ a => a.cast e)
  | congFst _ ih => exact fun b γ z x s h => ih b γ z (.inl x) s (by rw [arrive_prod]; exact h)
  | congSnd _ ih => exact fun b γ z x s h => ih b γ z (.inr x) s (by rw [arrive_prod]; exact h)
  | congPair _ _ ih ik =>
    intro b γ z x s h
    rw [arrive_prod] at h
    cases x <;> first | exact ih b _ _ _ _ h | exact ik b _ _ _ _ h
  | congLam _ _ ih => exact fun b γ z x s h => (ih b (γ, x) z s (h.2.push h.1)).drop
  | congFix _ _ ih ik => exact fix_equal ih ik
  | congSletLab _ _ ih ik => exact fun b γ z x s h => (ik b γ z x s h).bind (ih b γ z)
  | congSletReg _ _ ih ik => exact fun b γ z s h => (ik b γ z s h).bind (ih b γ z)
  | congApp _ _ ih => exact fun b γ z s h => ih b γ z _ s h.jump
  | congLet _ ih => exact fun b _ z s h => (ih b _ z s (h.bindVal _)).drop
  | congLetpair _ ih => exact fun b _ z s h => (ih b _ z s (h.pair _)).drop.drop
  | @congCase _ _ _ _ _ _ _ v _ _ _ _ _ _ ih ik =>
    intro b γ z s h
    simp only [test]
    cases e : (I).val v γ with
    | inl x => exact (ih b _ z s (h.left e)).drop
    | inr x => exact (ik b _ z s (h.right e)).drop
  | congOp v e _ ih => exact fun b _ _ _ h => (action (a := False) v e h).cong (fun _ => ih b)
  | congOpFresh v e f _ ih => exact fun b _ _ _ h => (actionFresh (a := False) v e f h).cong (fun _ => ih b)
  | andBeta1 _ _ ih _ | andBeta2 _ _ ih _ => exact fun _ γ w a s ha => (ih γ w a s ha).equal rfl
  | andEta _ _ ih _ =>
    exact fun _ γ w a s ha => (ih γ w a s ha).equal (by cases a <;> rfl)
  | topEta => exact fun _ _ _ a => a.elim
  | arrEta _ _ ih _ =>
    exact fun _ γ w a s ha => (ih γ w a s ha).equal (by simp only [test, Model.val]; rw [test_wk]; rfl)
  | stoupBetaLab _ _ ih _ =>
    exact fun _ γ w a s ha => (ih γ w a s ha).equal (by rw [test_ssubst]; rfl)
  | stoupBetaReg _ _ ih _ =>
    exact fun _ γ w s ha => (ih γ w s ha).equal (by rw [test_ssubst]; rfl)
  | arrBeta _ _ ih _ | letBeta _ _ ih _ | sumBetaL _ _ ih _ | sumBetaR _ _ ih _ =>
    exact fun _ γ w s ha => (ih γ w s ha).equal (by rw [test_one]; first | rfl | simp [test, Model.val])
  | prodBeta _ _ ih _ =>
    intro _ γ w s ha
    refine (ih γ w s ha).equal ?_
    rw [CTm.subst₂, test_subst, (I).substEnv_cons, (I).substEnv_cons, (I).substEnv_id]
    simp [test, Model.val]
  | prodEta _ _ ih _ =>
    intro _ γ w s ha
    refine (ih γ w s ha).equal ?_
    simp only [test, test_subst]
    rw [Subst.pair, (I).substEnv_cons, (I).substEnv_wk₂]
    simp [Model.val, Model.substEnv_cons, Model.substEnv_id]
    rfl
  | @sumEta _ _ _ _ _ _ _ _ _ v _ _ _ ih _ =>
    intro _ γ w s ha
    refine (ih γ w s ha).equal ?_
    simp only [test, test_one]
    cases (I).val v γ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      rw [CTm.substTop, test_subst, (I).substEnv_cons, (I).substEnv_wk] <;> simp [Model.val] <;> rfl
  | zeroEta v => exact fun _ γ => ((I).val v γ).elim
  | rewrite _ e _ _ ih _ =>
    intro _ γ z s h
    obtain ⟨w, m, _⟩ := h.choose_spec.2.2.2
    exact (ih γ z s h).equal (by rw [test_one, test_one, e γ ⟨w, m⟩])
  | fixBeta _ _ ih _ =>
    intro _ γ z x s h
    refine (ih γ z x s h).equal ?_
    simp only [test_ssubst, test]
    exact congrFun (unroll ..) s
  | fixNat _ _ ih _ => exact fun _ γ z x s h => (ih γ z x s h).equal (congrFun (test_nat ..) s)
  | fixDiag _ _ ih _ => exact fun _ γ z x s h => (ih γ z x s h).equal (congrFun (test_diag ..) s)
  | fixUnique _ _ wf _ _ _ _ ih ik => exact fix_unique wf ih ik
  | congInhale _ ih => exact fun b _ _ _ h => (inhale h False.elim).cong (fun _ => ih b)
  | congExhale _ i _ ih => exact fun b γ _ _ h => (exhale (a := False) h (i γ)).cong (fun _ => ih b)
  | congObserve _ i _ ih => exact fun b γ _ _ h => (observe (a := False) h (i γ)).cong (fun _ => ih b)
  | congNew _ ih => exact fun b _ _ _ h => (new (a := False) h).cong (fun _ => ih b)
  | ghostAssnInhale _ e _ ih | ghostAssnExhale _ e _ ih | ghostAssnObserve _ e _ ih =>
    intro _ γ z s h
    exact (ih γ z s h).equal (by rw [Assn.ext e])
  | congNewlock _ _ ih => exact fun b _ _ _ h => (newlock (a := False) h).cong (fun _ => ih b)
  | congDestroy _ ih => exact fun b γ z s h => ih b γ z s (destroy h)
  | congFork | congJoin | congDetach | congAcquire | congRelease =>
    exact fun _ _ _ _ _ => ⟨fun _ _ _ => False.elim, rfl⟩
  | law t _ dr _ ht hr _ =>
    have v := CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid
      (teqEq 𝔸) sat_teqEq_inner keepsEff_teqEq dr
    exact laws t ht v.1 hr

end SSA.HeapTest.Locks
