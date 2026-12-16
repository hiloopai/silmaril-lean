module

public import Silmaril.Proofs.SSA.RestrictiveExits.RefillOuter.Structural

/-! # Eleven exchanges and whole-lock cancellation. Adapted from Outer/Exchange. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Refill.Outer

open Ref SSA.Std Nom SepAlg Silmaril.SSA.RestrictiveExits.Outer
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

private theorem unframeRight {γ : (I).env Γ} {z : Box 𝔸} {s : State 𝔸}
    {P F : CAssn T Γ} (h : Here γ z ((P.star F).sat γ) s) :
    ∃ v, Here γ v (F.sat γ) s := by
  have h' : Here γ z ((F.star P).sat γ) s := h.map (by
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
theorem exchange (d : LawOn (eff 𝔸) (ax 𝔸) (CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)) HavocIndependence.withoutCreation true L r s P)
    (dr : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L r P ε))
    (ds : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L s P δ)) :
    Check (.eqReg true L r s P) := by
  cases d with
  | forkJoin h => exact (h.1 rfl).elim
  | forkFirst h => exact (h.2.1 rfl).elim
  | newlockDestroy h => exact (h.2.2 rfl).elim
  | acquireRelease =>
    rintro γ z e s ⟨_, _, _, ⟨_, _, ⟨_, _, a, _, p⟩, _, q⟩, r⟩
    have left {u v w : Obs} (h : Join u v w) (n : w = .none) : u = .none :=
      h.elim (fun j => j.1) (fun j => j.2.symm.trans n)
    have n := left p.2 (left q.2 (left r.2 e))
    rw [a.2] at n
    cases n
  | forkFork | joinJoin | acquireAcquire | detachFork | detachJoin | detachDetach
  | detachNewlock | detachAcquire | detachRelease | detachDestroy =>
    exact fun γ z _ u h => (rules dr γ z u h).equal rfl
  | forkPast _ _ _ _ _ _ t =>
    intro γ z _ u h
    obtain ⟨v, i⟩ := unframeRight h
    exact (rules dr γ z u h).equal (followed ((rules t γ v u i).has trivial)).symm
  | _ =>
    apply restrict
    apply rules
    refine CDer.law' ?_ dr ds
    rule_by_tag SSA.Ref.CLaw <;> assumption


theorem sound {j : CJudg T (eff 𝔸)}
    (d : Der (specs 𝔸) (eff 𝔸) (ax 𝔸) HavocIndependence.withoutCreation j) : Check j := by
  induction d with
  | base h => exact restrict (rules h)
  | step n d h ih => exact step n (d.mono (fun i a => ⟨(h i a).pinned, ih i a⟩))
  | law t d e => exact exchange t d e

end SSA.HeapTest.Refill.Outer
