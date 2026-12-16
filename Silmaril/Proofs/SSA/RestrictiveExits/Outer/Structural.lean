module

public import Silmaril.Proofs.SSA.RestrictiveExits.Outer.Selection
public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Rules

/-! # Outer structural steps preserve the heap test at both flags -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Outer.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

open _root_.SSA.Std
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m n : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open _root_.SSA.HeapTest

def Both (j : CJudg T (eff 𝔸)) :=
  CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j ∧ Holds (inner j)

private theorem original {j : CJudg T (eff 𝔸)} (h : Both j) : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j := h.1

-- Adapt the equational closure cases of HeapTest.rules. For rules whose
-- premises are ordinary typings or inner equations, reuse it directly.
theorem step {c : CRule} {j : CJudg T (eff 𝔸)} (ne : c ≠ .law)
    (d : CStep (specs 𝔸) (eff 𝔸) (ax 𝔸) Both c j) : Holds (inner j) := by
  cases d with
  | law => exact (ne rfl).elim
  | symmReg ih => exact fun b γ z s h => (ih.2 b γ z s h).symm
  | symmLab ih => exact fun b γ z x s h => (ih.2 b γ z x s h).symm
  | transReg ih ik => exact fun b γ z s h => (ih.2 b γ z s h).trans (ik.2 b γ z s h)
  | transLab ih ik => exact fun b γ z x s h => (ih.2 b γ z x s h).trans (ik.2 b γ z x s h)
  | eqConseq ih i => exact fun b γ z s h => ih.2 b γ z s (h.map (i γ))
  | eqNarrowReg ih i => exact fun b γ z s h => (ih.2 b γ z s h).map (fun _ _ a => a.sub i)
  | eqOr ih ik => exact fun b γ z s h => h.or.elim (ih.2 b γ z s) (ik.2 b γ z s)
  | eqEx ih =>
    intro b γ z s h
    obtain ⟨a, m⟩ := h.ex
    have k := (ih.2 b (γ, a) z s m).drop
    rwa [test_wk, test_wk] at k
  | eqBot => exact fun _ _ _ _ h => h.bot.elim
  | eqFrameReg ih _ =>
    intro b γ z s h
    obtain ⟨u, i, m⟩ := h.unframe
    exact (ih.2 b γ u s m).map (fun _ _ => i.restore)
  | effReg ih e => exact fun b γ z s h => (ih.2 b γ z s h).map (fun _ _ a => a.cast e)
  | eqSubLab ih i => exact fun b γ z x s h => ih.2 b γ z x s (h.sub i)
  | eqNarrowLab ih i => exact fun b γ z x s h => (ih.2 b γ z x s h).map (fun _ _ a => a.sub i)
  | eqFrameLab ih _ =>
    intro b γ z x s h
    obtain ⟨u, i, m⟩ := h.unframe
    exact (ih.2 b γ u x s m).map (fun _ _ => i.restore)
  | effLab ih e f => exact fun b γ z x s h => (ih.2 b γ z x s (h.cast f.symm)).map (fun _ _ a => a.cast e)
  | congFst ih => exact fun b γ z x s h => ih.2 b γ z (.inl x) s (by rw [arrive_prod]; exact h)
  | congSnd ih => exact fun b γ z x s h => ih.2 b γ z (.inr x) s (by rw [arrive_prod]; exact h)
  | congPair ih ik =>
    intro b γ z x s h
    rw [arrive_prod] at h
    cases x <;> first | exact ih.2 b _ _ _ _ h | exact ik.2 b _ _ _ _ h
  | congLam _ ih => exact fun b γ z x s h => (ih.2 b (γ, x) z s (h.2.push h.1)).drop
  | congFix ih ik => exact fix_equal (b := false) ih.2 ik.2
  | congSletLab ih ik => exact fun b γ z x s h => (ik.2 b γ z x s h).bind (ih.2 b γ z)
  | congSletReg ih ik => exact fun b γ z s h => (ik.2 b γ z s h).bind (ih.2 b γ z)
  | congApp ih _ => exact fun b γ z s h => ih.2 b γ z _ s h.jump
  | congLet ih => exact fun b _ z s h => (ih.2 b _ z s (h.bindVal _)).drop
  | congLetpair ih => exact fun b _ z s h => (ih.2 b _ z s (h.pair _)).drop.drop
  | @congCase _ _ _ _ _ _ _ v _ _ _ _ ih ik =>
    intro b γ z s h
    simp only [test]
    cases e : (I).val v γ with
    | inl x => exact (ih.2 b _ z s (h.left e)).drop
    | inr x => exact (ik.2 b _ z s (h.right e)).drop
  | congOp v e ih => exact fun b _ _ _ h => (_root_.SSA.HeapTest.action (a := False) v e h).cong (fun _ => ih.2 b)
  | congOpFresh v e f ih => exact fun b _ _ _ h => (actionFresh (a := False) v e f h).cong (fun _ => ih.2 b)
  | fixUnique _ _ wf _ ih ik => exact fix_unique (b := false) wf ih.2 ik.2
  | congInhale ih => exact fun b _ _ _ h => (inhale h False.elim).cong (fun _ => ih.2 b)
  | congExhale _ i ih => exact fun b γ _ _ h => (exhale (a := False) h (i γ)).cong (fun _ => ih.2 b)
  | congObserve _ i ih => exact fun b γ _ _ h => (observe (a := False) h (i γ)).cong (fun _ => ih.2 b)
  | congNew ih => exact fun b _ _ _ h => (new (a := False) h).cong (fun _ => ih.2 b)
  | congFork | congJoin | congDetach | congNewlock | congAcquire | congRelease | congDestroy =>
    exact fun _ _ _ _ _ => ⟨fun _ _ _ => False.elim, rfl⟩
  | _ =>
    apply rules
    rule_by_tag SSA.Ref.CDer <;> first | assumption | exact original ‹_›

end Silmaril.SSA.RestrictiveExits.Outer.Arguments
