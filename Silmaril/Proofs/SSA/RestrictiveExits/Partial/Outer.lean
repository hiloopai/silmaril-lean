module

public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Rules
public import Silmaril.SSA.RestrictiveExits.Partial.Defs
public import Silmaril.SSA.RestrictiveExits.Outer.Thms

/-! Outer structural steps and the thirteen laws including both lock cancellations. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open Silmaril.SSA.RestrictiveExits.Outer Silmaril.SSA.RestrictiveExits.Partial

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
  | congOp v e ih => exact fun b _ _ _ h => (action (a := False) v e h).cong (fun _ => ih.2 b)
  | congOpFresh v e f ih => exact fun b _ _ _ h => (actionFresh (a := False) v e f h).cong (fun _ => ih.2 b)
  | fixUnique _ _ wf _ ih ik => exact fix_unique (b := false) wf ih.2 ik.2
  | congInhale ih => exact fun b _ _ _ h => (inhale h False.elim).cong (fun _ => ih.2 b)
  | congExhale _ i ih => exact fun b γ _ _ h => (exhale (a := False) h (i γ)).cong (fun _ => ih.2 b)
  | congObserve _ i ih => exact fun b γ _ _ h => (observe (a := False) h (i γ)).cong (fun _ => ih.2 b)
  | congNew ih => exact fun b _ _ _ h => (new (a := False) h).cong (fun _ => ih.2 b)
  | congNewlock _ ih => exact fun b _ _ _ h => (newlock (a := False) h).cong (fun _ => ih.2 b)
  | congDestroy ih => exact fun b γ z s h => ih.2 b γ z s (destroy h)
  | congFork | congJoin | congDetach | congAcquire | congRelease =>
    exact fun _ _ _ _ _ => ⟨fun _ _ _ => False.elim, rfl⟩
  | _ =>
    apply rules
    rule_by_tag SSA.Ref.CDer <;> first | assumption | exact original ‹_›

private theorem unframeRight {γ : (I).env Γ} {z : Owned 𝔸} {s : State 𝔸}
    {P F : CAssn T Γ} (h : At γ z ((P.star F).sat γ) s) :
    ∃ v, At γ v (F.sat γ) s := by
  have h' : At γ z ((F.star P).sat γ) s := h.map (by
    rintro _ ⟨u, v, p, q, j⟩
    exact ⟨v, u, q, p, join_comm j⟩)
  obtain ⟨v, _, k⟩ := h'.unframe
  exact ⟨v, k⟩

omit [Infinite 𝔸] in
private theorem followed {X Y : Type} {f : Cmd 𝔸 X} {s : State 𝔸} (h : Has f s) :
    seq f (fun _ => signal (X := Y)) s = signal s := by
  apply Ans.ext
  · funext b y
    simp [seq, signal, Ans.bind]
  · simpa only [Has, seq, signal, Ans.bind, and_true, eq_iff_iff, iff_true] using h

variable {L : LTyR (thr 𝔸).parts Γ l} {r s : CTm (thr 𝔸) Γ l .reg} {P : CAssn (thr 𝔸) Γ}
  {ε δ : Fx}

-- Most thread exchanges immediately signal on both sides. In fork-past
-- only one side starts with a fork. The total premise on the other side
-- supplies either a mark already or a finite path to the fork.
theorem exchange (d : LawOn (eff 𝔸) (ax 𝔸) (CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)) withoutForkCancellation true L r s P)
    (dr : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L r P ε))
    (ds : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L s P δ)) :
    Holds (.eqReg false L r s P) := by
  cases d with
  | forkJoin h => exact (h.1 rfl).elim
  | forkFirst h => exact (h.2 rfl).elim
  | newlockDestroy =>
    intro _ γ z s h
    refine (rules dr γ z s h).equal ?_
    simp only [test, test_wk (𝔸 := 𝔸), skipNew, test_wait]
  | acquireRelease =>
    rintro _ γ z s ⟨w, ⟨e, _⟩, _, _, _, ⟨_, _, ⟨_, _, a, _, p⟩, _, q⟩, r⟩
    have left {u v w : Obs} (h : Join u v w) (n : w = .none) : u = .none :=
      h.elim (fun j => j.1) (fun j => j.2.symm.trans n)
    have n := left p.2 (left q.2 (left r.2 e))
    rw [a.2] at n
    cases n
  | detachNewlock =>
    intro _ γ z s h
    refine (rules dr γ z s h).equal ?_
    simp only [test, skipNew, wait_signal]
  | forkFork | joinJoin | acquireAcquire | detachFork | detachJoin | detachDetach
  | detachAcquire | detachRelease | detachDestroy =>
    exact fun _ γ z u h => (rules dr γ z u h).equal rfl
  | forkPast _ _ _ _ _ _ t =>
    intro _ γ z u h
    obtain ⟨v, i⟩ := unframeRight h
    exact (rules dr γ z u h).equal (followed ((rules t γ v u i).has trivial)).symm
  | _ =>
    apply rules
    refine CDer.law' ?_ dr ds
    rule_by_tag SSA.Ref.CLaw <;> assumption

theorem sound {j : CJudg T (eff 𝔸)}
    (d : Der (specs 𝔸) (eff 𝔸) (ax 𝔸) withoutForkCancellation j) : Holds (inner j) := by
  induction d with
  | base h => exact rules h
  | step n d h ih => exact step n (d.mono (fun i a => ⟨(h i a).pinned, ih i a⟩))
  | law t d e => exact exchange t d e

end SSA.HeapTest.Locks
