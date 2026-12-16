module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Write

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k l : WStore A V} {B : Finset A}

private theorem advance {U : View A} (key : h.val.val τ = some (.view U))
    (st : (raW A V).Step (storeThen τ x v c) h B d k) :
    d = c ∧ ∃ M H, k.val.val τ = some (.view M) ∧ k.val.val x = some (.hist H) ∧ U.ts x < M.ts x := by
  obtain ⟨_, eq, ne, _, _, _, _, a, _, ⟨T, H, t, rfl, rfl, lt, _, rfl, rfl⟩, out⟩ := write_inv st
  cases key.symm.trans a
  rw [out]
  exact ⟨eq, _, _, Store.put_val_self .., by rw [Store.put_val_ne _ _ ne.symm, Store.put_val_self],
    by simpa using lt⟩

private theorem twoSafe (cur : AtLast h.val τ x) :
    ¬ (raW A V).Faults (storeThen τ x b (storeThen τ x v (Tree.ret ()))) h := by
  obtain ⟨U, H, key, hist, _⟩ := cur
  intro f
  rcases faults_node f with err | ⟨_, _, _, st, rest⟩
  · exact sub_step_ne_none.mpr (write_ne_none_iff.mpr ⟨U, H, key, hist⟩) err
  obtain ⟨rfl, M, K, key', hist', _⟩ := advance key st
  rcases faults_node rest with err | ⟨_, _, _, st', f'⟩
  · exact sub_step_ne_none.mpr (write_ne_none_iff.mpr ⟨M, K, key', hist'⟩) err
  rw [(write_inv st').2.1] at f'
  exact (raW A V).not_faults_ret f'

omit [Infinite A] in
/-- Distinct keys suffice for a well-formed current singleton with arbitrary nominal payload. -/
theorem atLast_nonempty (τ x : A) (ne : τ ≠ x) (v : V) :
    ∃ h : WStore A V, AtLast h.val τ x := by
  let H := (Hist.empty : Hist A V).add 0 (v, View.zero)
  let w := (Store.empty.put x (some (.hist H))).put τ (some (.view View.zero))
  have key : w.val τ = some (.view View.zero) := Store.put_val_self ..
  have hist : w.val x = some (.hist H) := by simp [w, Store.put_val, ne.symm]
  have cells (y : A) (c : Cell A V) (e : w.val y = some c) :
      c = .view View.zero ∨ c = .hist H := by
    by_cases a : y = τ
    · subst y; exact .inl (Option.some.inj (e.symm.trans key))
    by_cases b : y = x
    · subst y; exact .inr (Option.some.inj (e.symm.trans hist))
    simp [w, Store.put_val, a, b] at e
  have last : H.Last 0 := by
    refine ⟨by simp [H], fun t msg => ?_⟩
    by_contra gt
    simp [H, Hist.empty, Hist.add_msg, show t ≠ 0 by omega] at msg
  have wf : WF w := by
    intro a c U ac uv y K k
    rcases cells y _ k with bad | eq
    · cases bad
    cases eq
    suffices U = View.zero by rw [this]; exact last.1
    rcases cells a c ac with rfl | rfl
    · exact uv
    obtain ⟨t, z, m⟩ := uv
    have ht := last.2 t (by rw [m]; exact Option.some_ne_none _)
    rw [Nat.eq_zero_of_le_zero ht] at m
    exact (Prod.mk.inj (Option.some.inj m)).2.symm
  exact ⟨⟨w, wf⟩, View.zero, H, key, hist, last⟩

/-- Exact-store refinement fails even on a current history. A one-write run
advances the view by one, whereas every two-write exit advances it by at least two. -/
theorem eliminate_not_exact (cur : AtLast h.val τ x) (b v : V) :
    ¬ (raW A V).RefAt (storeThen τ x v (Tree.ret ()))
      (storeThen τ x b (storeThen τ x v (Tree.ret ()))) h := by
  intro ref
  have inc := (ref.resolve_left (twoSafe cur)).2.1
  obtain ⟨U, H, a, k, last⟩ := cur
  have ne : τ ≠ x := by rintro rfl; rw [a] at k; cases k
  let t := U.ts x + 1
  let M := U.set x t
  let w := (h.val.put x (some (.hist (H.add t (v, M))))).put τ (some (.view M))
  have free : H.msg t = none := by
    by_contra p
    have := last.2 t p
    omega
  have o : Out τ x (writeF x v) h.val () w :=
    ⟨ne, _, _, _, _, a, k, ⟨U, H, t, rfl, rfl, Nat.lt_succ_self _, free, rfl, rfl⟩, rfl⟩
  let l : WStore A V := ⟨w, h.wf.write o⟩
  have st := write_step (k := l) (Tree.finSupp_ret ()) o
  obtain ⟨_, _, _, r, eq⟩ := inc _ ⟨∅, (), l, Exits.step_empty st (.ret ..), rfl⟩
  have same := (Prod.mk.inj (Res.mk_empty_eq eq)).2
  obtain ⟨_, _, _, _, s, r', _⟩ := exits_node r
  obtain ⟨rfl, T, _, a', _, lt⟩ := advance a s
  obtain ⟨_, _, _, _, s', r'', _⟩ := exits_node r'
  obtain ⟨rfl, T', _, a'', _, lt'⟩ := advance a' s'
  rw [← ((raW A V).exits_ret_iff.mp r'').2.2, same] at a''
  have al : l.val.val τ = some (.view M) := Store.put_val_self ..
  cases al.symm.trans a''
  simp [M, t] at lt'
  omega

end Silmaril.Proofs.SSA.RAMovingFrame
