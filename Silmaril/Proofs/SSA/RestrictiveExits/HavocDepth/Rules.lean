module

public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Laws
public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Feedback
public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Threads
public import Silmaril.SSA.Krishnaswami.Conc.MetaRules.Thms

/-! Joint induction on original typings and inner equations, adapting `Cycles.Rules`.
The read-only part of the invariant is essential for `eqEffectReg` and `eqEffectLab`. -/

@[expose] public section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸
variable {σ : Schedule}

/-- Share the typing and equational closure rules with the selected
outer calculus. Law instances need the chosen schedule. Invariant
restoration additionally uses the stopped schedule. -/
theorem core {j : CJudg T (eff 𝔸)} {c : CRule} (nl : c ≠ .law) (ni : c ≠ .roInv)
    (d : CStep (specs 𝔸) (eff 𝔸) (ax 𝔸) (Holds σ) c j) : Holds σ j := by
  cases d with
  | stoup => exact fun _ _ _ _ h => stoup h
  | fst _ ih => exact fun γ z x s h => ih γ z (.inl x) s (by rw [land_prod]; exact h)
  | snd _ ih => exact fun γ z x s h => ih γ z (.inr x) s (by rw [land_prod]; exact h)
  | pair _ ih ik =>
    intro γ z x s h
    rw [land_prod] at h
    cases x <;> first | exact ih _ _ _ _ h | exact ik _ _ _ _ h
  | top => exact fun _ _ x => x.elim
  | lam _ ih => exact fun γ z x s h => (ih (γ, x.1) z x.2 s (h.2.push h.1)).drop
  | fix ih ik => exact fix_type ih ik
  | fixTotal _ _ wf ih ik => exact fix_total wf ih ik
  | sletLab _ ih ik => exact fun γ z x s h => Valid.bind (ik γ z x s h) (ih γ z)
  | sletReg _ ih ik => exact fun γ z n s h => Valid.bind (ik γ z n s h) (ih γ z)
  | forgetLab ih => exact fun γ z x s h => Good.mono (ih γ z x s h) False.elim id (fun _ _ => id) (fun _ _ => id)
  | forgetReg ih => exact fun γ z n s h => Good.mono (ih γ z n s h) False.elim id (fun _ _ => id) (fun _ _ => id)
  | subLab _ ih i => exact fun γ z x s h => (ih γ z x s (arrive.sub h i)).down (i.sound.2 (reply x)).1
  | narrowLab _ ih i => exact fun γ z x s h => (ih γ z x s h).narrow i
  | narrowReg _ ih i => exact fun γ z n s h => (ih γ z n s h).narrow i
  | meet _ ih ik =>
    rintro γ z x s ⟨a, h⟩
    rw [LTyR.at_meet] at h
    rw [promise, LTyR.fx_meet]
    exact h.or.elim (fun j => (ih γ z x s ⟨a, j⟩).down And.left) (fun j => (ik γ z x s ⟨a, j⟩).down And.right)
  | frameLab _ ih _ =>
    intro γ z x s h
    obtain ⟨u, i, a⟩ := arrive.unframe h
    rw [promise, LTyR.fx_star]
    exact (ih γ u x s a).frame i
  | frameReg _ ih _ =>
    intro γ z n s h
    obtain ⟨u, i, a⟩ := h.unframe
    exact (ih γ u n s a).frame i
  | exLab _ ih =>
    intro γ z x s h
    obtain ⟨a, m⟩ := arrive.ex h
    rw [promise, LTyR.fx_ex, ← test_wk _ γ a]
    exact (ih (γ, a) z x s m).drop
  | exReg _ ih =>
    intro γ z n s h
    obtain ⟨a, m⟩ := h.ex
    rw [← test_wk _ γ a]
    exact (ih (γ, a) z n s m).drop
  | app _ ih v i => exact fun γ z n s h => (ih γ z (_, n) s h.jump).down i.1
  | let_ _ ih => exact fun _ z n s h => (ih _ z n s (h.bindVal _)).drop
  | letpair _ ih => exact fun _ z n s h => (ih _ z n s (h.pair _)).drop.drop
  | @case _ _ _ _ _ _ _ v _ _ _ _ ih ik =>
    intro γ z n s h
    simp only [test]
    cases e : (I).val v γ with
    | inl x => exact (ih _ z n s (h.left e)).drop.down And.left
    | inr x => exact (ik _ z n s (h.right e)).drop.down And.right
  | abort _ v => exact fun γ => ((I).val v γ).elim
  | conseq _ ih i => exact fun γ z n s h => ih γ z n s (h.map (i γ))
  | or _ ih ik => exact fun γ z n s h => h.or.elim (ih γ z n s) (ik γ z n s)
  | bot => exact fun _ _ _ _ h => h.bot.elim
  | op _ v e ih =>
    intro γ z n s h
    simp only [test]
    exact prefix_type (π := id) (action v e h) update_ro ih
  | opFresh _ v e f ih =>
    intro γ z n s h
    simp only [test]
    exact prefix_type (π := id) (actionFresh v e f h) update_ro ih
  | inhale ih =>
    intro γ z n s h
    simp only [test]
    exact prefix_type (retain forget_add (inhale h False.elim)) False.elim ih
  | inhaleTotal k ih =>
    intro γ z n s h
    simp only [test]
    exact prefix_type (retain forget_add (inhale h (fun _ => k))) False.elim ih
  | exhale _ _ i ih =>
    intro γ z n s h
    simp only [test]
    exact prefix_type (retain forget_remove (exhale h (i γ))) False.elim ih
  | observe _ _ i ih =>
    intro γ z n s h
    simp only [test]
    exact prefix_type (π := id) (observe h (i γ)) (fun _ _ => rfl) ih
  | new _ ih =>
    intro γ z n s h
    simp only [test]
    exact prefix_type (π := id) (new h) False.elim ih
  | fork _ ih ik | forkTotal _ _ ih ik =>
    cases σ
    · exact fun _ _ _ _ _ => stopped.down And.left
    · exact fun _ _ _ _ h => (fork_type h ih ik (fun _ i => i.1)).down And.left
  | join ih =>
    cases σ
    · exact fun _ _ _ _ _ => stopped.down And.left
    · exact fun γ z n s h => (ih γ z n s (Locks.joined h)).down And.right
  | joinTotal _ ih =>
    cases σ
    · exact fun _ _ _ _ _ => stopped.down And.left
    · exact fun γ z n s h => (ih γ z n s (Locks.joinedTotal h)).down And.right
  | detach _ e ih =>
    cases σ
    · exact fun _ _ _ _ _ => stopped.down And.left
    · exact fun γ z n s h => (ih γ z n s (Locks.detached e h)).down And.right
  | newlock _ _ _ ih =>
    cases σ
    · exact fun _ _ _ _ _ => stopped.down And.left
    · rename_i eager
      intro γ z n s h
      simp only [test, Schedule.thread]
      exact prefix_type (σ := .live eager) (π := id) (Locks.newlock h) False.elim ih
  | acquire _ _ ih | acquire1 _ _ ih =>
    cases σ
    · exact fun _ _ _ _ _ => stopped.down And.left
    · exact fun _ _ _ _ h => change_type (Locks.acquire h) ih
  | release _ _ ih =>
    cases σ
    · exact fun _ _ _ _ _ => stopped.down And.left
    · exact fun _ _ _ _ h => change_type (Locks.release h) ih
  | destroy _ ih =>
    cases σ
    · exact fun _ _ _ _ _ => stopped.down And.left
    · exact fun _ _ _ _ h => change_type (Locks.destroy h) ih
  | subEffectReg _ ih i => exact fun γ z n s h => (ih γ z n s h).down i.1
  | thenReg _ ih δ => exact fun γ z n s h => (ih γ z n s h).then_ δ
  | thenLab _ ih δ =>
    intro γ z x s h
    rw [land, arrive, LTyR.at_seq] at h
    rw [promise, LTyR.fx_seq_apply]
    exact (ih γ z x s h).then_ δ
  | roInv => exact (ni rfl).elim
  | eqEffectReg _ ih he ik =>
    exact fun γ z n s h => (ih γ z n s h).transfer (fun t i => (he rfl γ z n t (h.up i)).2) (ik γ z n s h)
  | eqEffectLab _ ih e he ik =>
    exact fun γ z x s h => (ih γ z x s (arrive.cast h e.symm)).transfer
      (fun t i => (he rfl γ z x t (arrive.up h i)).2) (ik γ z x s h)
  | reflReg ih => exact fun _ γ z n s h => (ih γ z n s h).equal rfl
  | reflLab ih => exact fun _ γ z x s h => (ih γ z x s h).equal rfl
  | symmReg ih => exact fun b γ z n s h => (ih b γ z n s h).symm
  | symmLab ih => exact fun b γ z x s h => (ih b γ z x s h).symm
  | transReg ih ik => exact fun b γ z n s h => (ih b γ z n s h).trans (ik b γ z n s h)
  | transLab ih ik => exact fun b γ z x s h => (ih b γ z x s h).trans (ik b γ z x s h)
  | eqConseq ih i => exact fun b γ z n s h => ih b γ z n s (h.map (i γ))
  | eqNarrowReg ih i => exact fun b γ z n s h => (ih b γ z n s h).map (fun _ _ a => arrive.sub a i)
  | eqOr ih ik => exact fun b γ z n s h => h.or.elim (ih b γ z n s) (ik b γ z n s)
  | eqEx ih =>
    intro b γ z n s h
    obtain ⟨a, m⟩ := h.ex
    have k := (ih b (γ, a) z n s m).drop
    rwa [test_wk, test_wk] at k
  | eqBot => exact fun _ _ _ _ _ h => h.bot.elim
  | eqFrameReg ih _ =>
    intro b γ z n s h
    obtain ⟨u, i, m⟩ := h.unframe
    exact (ih b γ u n s m).map (fun _ _ => i.restore)
  | effReg ih e => exact fun b γ z n s h => (ih b γ z n s h).map (fun _ _ a => arrive.cast a e)
  | eqSubLab ih i => exact fun b γ z x s h => ih b γ z x s (arrive.sub h i)
  | eqNarrowLab ih i => exact fun b γ z x s h => (ih b γ z x s h).map (fun _ _ a => arrive.sub a i)
  | eqFrameLab ih _ =>
    intro b γ z x s h
    obtain ⟨u, i, m⟩ := arrive.unframe h
    exact (ih b γ u x s m).map (fun _ _ => i.restore)
  | effLab ih e f => exact fun b γ z x s h => (ih b γ z x s (h.cast f.symm)).map (fun _ _ a => arrive.cast a e)
  | congFst ih => exact fun b γ z x s h => ih b γ z (.inl x) s (by rw [land_prod]; exact h)
  | congSnd ih => exact fun b γ z x s h => ih b γ z (.inr x) s (by rw [land_prod]; exact h)
  | congPair ih ik =>
    intro b γ z x s h
    rw [land_prod] at h
    cases x <;> first | exact ih b _ _ _ _ h | exact ik b _ _ _ _ h
  | congLam _ ih => exact fun b γ z x s h => (ih b (γ, x.1) z x.2 s (h.2.push h.1)).drop
  | congFix ih ik => exact fix_equal ih ik
  | congSletLab ih ik => exact fun b γ z x s h => (ik b γ z x s h).bind (ih b γ z)
  | congSletReg ih ik => exact fun b γ z n s h => (ik b γ z n s h).bind (ih b γ z)
  | congApp ih _ => exact fun b γ z n s h => ih b γ z (_, n) s h.jump
  | congLet ih => exact fun b _ z n s h => (ih b _ z n s (h.bindVal _)).drop
  | congLetpair ih => exact fun b _ z n s h => (ih b _ z n s (h.pair _)).drop.drop
  | @congCase _ _ _ _ _ _ _ v _ _ _ _ ih ik =>
    intro b γ z n s h
    simp only [test]
    cases e : (I).val v γ with
    | inl x => exact (ih b _ z n s (h.left e)).drop
    | inr x => exact (ik b _ z n s (h.right e)).drop
  | congOp v e ih =>
    intro b γ z n s h
    simp only [test]
    exact prefix_eq (π := id) (action (a := False) v e h) (fun _ => ih b)
  | congOpFresh v e f ih =>
    intro b γ z n s h
    simp only [test]
    exact prefix_eq (π := id) (actionFresh (a := False) v e f h) (fun _ => ih b)
  | andBeta1 ih _ | andBeta2 ih _ => exact fun _ γ w a s ha => (ih γ w a s ha).equal rfl
  | andEta ih _ =>
    exact fun _ γ w a s ha => (ih γ w a s ha).equal (by cases a <;> rfl)
  | topEta => exact fun _ _ _ a => a.elim
  | arrEta ih _ =>
    exact fun _ γ w a s ha => (ih γ w a s ha).equal (by simp only [test, Model.val]; rw [test_wk]; rfl)
  | stoupBetaLab ih _ =>
    exact fun _ γ w a s ha => (ih γ w a s ha).equal (by rw [test_ssubst]; rfl)
  | stoupBetaReg ih _ =>
    exact fun _ γ w n s ha => (ih γ w n s ha).equal (by rw [test_ssubst]; rfl)
  | arrBeta ih _ | letBeta ih _ | sumBetaL ih _ | sumBetaR ih _ =>
    exact fun _ γ w n s ha => (ih γ w n s ha).equal (by rw [test_one]; first | rfl | simp [test, Model.val])
  | prodBeta ih _ =>
    intro _ γ w n s ha
    refine (ih γ w n s ha).equal ?_
    rw [CTm.subst₂, test_subst, (I).substEnv_cons, (I).substEnv_cons, (I).substEnv_id]
    simp [test, Model.val]
  | prodEta ih _ =>
    intro _ γ w n s ha
    refine (ih γ w n s ha).equal ?_
    simp only [test, test_subst]
    rw [Subst.pair, (I).substEnv_cons, (I).substEnv_wk₂]
    simp [Model.val, Model.substEnv_cons, Model.substEnv_id]
    rfl
  | @sumEta _ _ _ _ _ _ _ _ _ v _ ih _ =>
    intro _ γ w n s ha
    refine (ih γ w n s ha).equal ?_
    simp only [test, test_one]
    cases (I).val v γ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      rw [CTm.substTop, test_subst, (I).substEnv_cons, (I).substEnv_wk] <;> simp [Model.val] <;> rfl
  | zeroEta v => exact fun _ γ => ((I).val v γ).elim
  | rewrite _ e ih _ =>
    intro _ γ z n s h
    obtain ⟨w, m, _⟩ := h.box.choose_spec.2.2
    exact (ih γ z n s h).equal (by rw [test_one, test_one, e γ ⟨w, m⟩])
  | fixBeta ih _ =>
    intro _ γ z x s h
    refine (ih γ z x s h).equal ?_
    simp only [test_ssubst, test]
    exact congrFun (unroll ..) s
  | fixNat ih _ => exact fun _ γ z x s h => (ih γ z x s h).equal (congrFun (test_nat ..) s)
  | fixDiag ih _ => exact fun _ γ z x s h => (ih γ z x s h).equal (congrFun (test_diag ..) s)
  | fixUnique _ _ wf _ ih ik => exact fix_unique wf ih ik
  | congInhale ih =>
    intro b γ z n s h
    simp only [test]
    exact prefix_eq (retain forget_add (inhale (a := False) h False.elim)) (fun _ => ih b)
  | congExhale _ i ih =>
    intro b γ z n s h
    simp only [test]
    exact prefix_eq (retain forget_remove (exhale (a := False) h (i γ))) (fun _ => ih b)
  | congObserve _ i ih =>
    intro b γ z n s h
    simp only [test]
    exact prefix_eq (π := id) (observe (a := False) h (i γ)) (fun _ => ih b)
  | congNew ih =>
    intro b γ z n s h
    simp only [test]
    exact prefix_eq (π := id) (new (a := False) h) (fun _ => ih b)
  | ghostAssnInhale _ e ih | ghostAssnExhale _ e ih | ghostAssnObserve _ e ih =>
    intro _ γ z n s h
    exact (ih γ z n s h).equal (by rw [Assn.ext e])
  | congFork _ ih ik =>
    cases σ
    · exact fun _ _ _ _ _ _ => ⟨fun _ _ _ => False.elim, rfl⟩
    · exact fun b _ _ _ _ h => fork_cong h (fun _ => ih b) (fun _ => ik b)
  | congJoin ih =>
    cases σ
    · exact fun _ _ _ _ _ _ => ⟨fun _ _ _ => False.elim, rfl⟩
    · exact fun b γ z n s h => ih b γ z n s (Locks.joined h)
  | congDetach e ih =>
    cases σ
    · exact fun _ _ _ _ _ _ => ⟨fun _ _ _ => False.elim, rfl⟩
    · exact fun b γ z n s h => ih b γ z n s (Locks.detached e h)
  | congNewlock _ ih =>
    cases σ
    · exact fun _ _ _ _ _ _ => ⟨fun _ _ _ => False.elim, rfl⟩
    · rename_i eager
      intro b γ z n s h
      simp only [test, Schedule.thread]
      exact prefix_eq (σ := .live eager) (π := id) (Locks.newlock (a := False) h) (fun _ => ih b)
  | congAcquire ih =>
    cases σ
    · exact fun _ _ _ _ _ _ => ⟨fun _ _ _ => False.elim, rfl⟩
    · exact fun b _ _ _ _ h => change_eq (Locks.acquire h) (fun _ => ih b)
  | congRelease ih =>
    cases σ
    · exact fun _ _ _ _ _ _ => ⟨fun _ _ _ => False.elim, rfl⟩
    · exact fun b _ _ _ _ h => change_eq (Locks.release h) (fun _ => ih b)
  | congDestroy ih =>
    cases σ
    · exact fun _ _ _ _ _ _ => ⟨fun _ _ _ => False.elim, rfl⟩
    · exact fun b _ _ _ _ h => change_eq (Locks.destroy h) (fun _ => ih b)
  | law => exact (nl rfl).elim

/-- Derivations at the inner flag pass all three tests. -/
theorem rules {j : CJudg T (eff 𝔸)} (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j) : Holds σ j := by
  refine CDerOn.induction_step (motive := fun j => ∀ τ, Holds τ j) ?_ d.toOn σ
  intro c _ _ h τ
  by_cases nl : c = .law
  · subst c
    cases h with
    | law t ht hr _ =>
      have v := CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid
        (teqEq 𝔸) sat_teqEq_inner keepsEff_teqEq hr.1.toCDer
      exact laws t (fun i x => (ht i x).2 τ) v.1 (hr.2 τ)
  by_cases ni : c = .roInv
  · subst c
    cases h with
    | roInv _ ih ro _ _ δ =>
      intro γ z n s a
      obtain ⟨u, i, k⟩ := a.unframe
      cases τ with
      | stopped =>
        have v := ih.2 .stopped γ u n s (k.map (fun _ => And.left))
        exact ((v.inv ro (k.map (fun _ => And.right))).frame i).then_ δ
      | live e =>
        obtain ⟨w, g, p⟩ := k
        have v := ih.2 .stopped γ w n s (p.map (fun _ => And.left))
        exact ((readonly g (v.inv ro (p.map (fun _ => And.right))) ro).frame i).then_ δ
  exact core nl ni (h.mono (fun _ p => p.2 τ))

end SSA.HeapTest.Depth
