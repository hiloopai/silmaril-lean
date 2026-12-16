module

public import Silmaril.Proofs.SSA.RestrictiveExits.RefillOuter.Check

/-! # Outer closure without obligations, adapted from Outer/Structural. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Refill.Outer

open Ref SSA.Std Nom SepAlg Silmaril.SSA.RestrictiveExits.Outer
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

def Both (j : CJudg T (eff 𝔸)) :=
  CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j ∧ Check j

private theorem original {j : CJudg T (eff 𝔸)} (h : Both j) : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j := h.1

-- Adapt the equational closure cases of Refill.rules. For rules whose
-- premises are ordinary typings or inner equations, reuse it directly.
theorem step {c : CRule} {j : CJudg T (eff 𝔸)} (ne : c ≠ .law)
    (d : CStep (specs 𝔸) (eff 𝔸) (ax 𝔸) Both c j) : Check j := by
  cases d with
  | law => exact (ne rfl).elim
  | symmReg ih => exact fun γ z b s h => (ih.2 γ z b s h).symm
  | symmLab ih => exact fun γ z b x s h => (ih.2 γ z b x s h).symm
  | transReg ih ik => exact fun γ z b s h => (ih.2 γ z b s h).trans (ik.2 γ z b s h)
  | transLab ih ik => exact fun γ z b x s h => (ih.2 γ z b x s h).trans (ik.2 γ z b x s h)
  | eqConseq ih i => exact fun γ z b s h => ih.2 γ z b s (h.map (i γ))
  | eqNarrowReg ih i => exact fun γ z b s h => (ih.2 γ z b s h).map (fun _ _ a => a.sub i)
  | eqOr ih ik => exact fun γ z b s h => h.or.elim (ih.2 γ z b s) (ik.2 γ z b s)
  | eqEx ih =>
    intro γ z b s h
    obtain ⟨a, m⟩ := h.ex
    have k := (ih.2 (γ, a) z b s m).drop
    rwa [test_wk, test_wk] at k
  | eqBot => exact fun _ _ _ _ h => h.bot.elim
  | eqFrameReg ih _ =>
    intro γ z b s h
    obtain ⟨u, i, m⟩ := h.unframe
    exact (ih.2 γ u (i.2.1.trans b) s m).map (fun _ t p => i.restore (s := base t) p)
  | effReg ih e => exact fun γ z b s h => (ih.2 γ z b s h).map (fun _ _ a => a.cast e)
  | eqSubLab ih i => exact fun γ z b x s h => ih.2 γ z b x s (h.sub i)
  | eqNarrowLab ih i => exact fun γ z b x s h => (ih.2 γ z b x s h).map (fun _ _ a => a.sub i)
  | eqFrameLab ih _ =>
    intro γ z b x s h
    obtain ⟨u, i, m⟩ := h.unframe
    exact (ih.2 γ u (i.2.1.trans b) x s m).map (fun _ t p => i.restore (s := base t) p)
  | effLab ih e f => exact fun γ z b x s h => (ih.2 γ z b x s (h.cast f.symm)).map (fun _ _ a => a.cast e)
  | congFst ih => exact fun γ z b x s h => ih.2 γ z b (.inl x) s (by rw [arrive_prod]; exact h)
  | congSnd ih => exact fun γ z b x s h => ih.2 γ z b (.inr x) s (by rw [arrive_prod]; exact h)
  | congPair ih ik =>
    intro γ z b x s h
    rw [arrive_prod] at h
    cases x <;> first | exact ih.2 _ _ b _ _ h | exact ik.2 _ _ b _ _ h
  | congLam _ ih => exact fun γ z b x s h => (ih.2 (γ, x) z b s (h.2.push h.1)).drop
  | congFix ih ik => exact fix_equal ih.2 ik.2
  | congSletLab ih ik => exact fun γ z b x s h => (ik.2 γ z b x s h).bind (ih.2 γ z b)
  | congSletReg ih ik => exact fun γ z b s h => (ik.2 γ z b s h).bind (ih.2 γ z b)
  | congApp ih _ => exact fun γ z b s h => ih.2 γ z b _ s h.jump
  | congLet ih => exact fun _ z b s h => (ih.2 _ z b s (h.bindVal _)).drop
  | congLetpair ih => exact fun _ z b s h => (ih.2 _ z b s (h.pair _)).drop.drop
  | @congCase _ _ _ _ _ _ _ v _ _ _ _ ih ik =>
    intro γ z b s h
    simp only [test]
    cases e : (I).val v γ with
    | inl x => exact (ih.2 _ z b s (h.left e)).drop
    | inr x => exact (ik.2 _ z b s (h.right e)).drop
  | congOp v e ih => exact fun _ _ b _ h => under b (Refill.action (a := False) v e h) ih.2
  | congOpFresh v e f ih => exact fun _ _ b _ h => under b (actionFresh (a := False) v e f h) ih.2
  | fixUnique _ _ wf _ ih ik => exact fix_unique wf ih.2 ik.2
  | congInhale ih => exact fun _ _ b _ h => under b (inhale h False.elim) ih.2
  | congExhale _ i ih => exact fun γ _ b _ h => under b (exhale (a := False) h (i γ)) ih.2
  | congObserve _ i ih => exact fun γ _ b _ h => under b (observe (a := False) h (i γ)) ih.2
  | congNew ih => exact fun _ _ b _ h => under b (new (a := False) h) ih.2
  | congFork | congJoin | congDetach | congNewlock | congAcquire | congRelease | congDestroy =>
    exact fun _ _ _ _ _ => ⟨fun _ _ _ => False.elim, rfl⟩
  | _ =>
    apply restrict
    apply rules
    rule_by_tag SSA.Ref.CDer <;> first | assumption | exact original ‹_›

end SSA.HeapTest.Refill.Outer
