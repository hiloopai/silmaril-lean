module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Write
import Silmaril.Proofs.SSA.RAMovingFrame.History
import Silmaril.Proofs.SSA.RAMovingFrame.Outcomes
import Mathlib.Data.Finset.Max

/-!
With an interior hole, write at the first legal time. In any matching
execution the second write is later. The embedded time must cover it.
Such a stretch pushes the last old message beyond both new writes
and beyond the entire initial history.
-/

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k : WStore A V} {B : Finset A}
  {U : View A} {H : Hist A V}

omit [DecidableEq A] [Infinite A] [Nominal A V] in
private theorem lastExists (m : ∃ n, H.msg n ≠ none) : ∃ n, H.Last n := by
  classical
  obtain ⟨s, hs⟩ := H.fin
  let f := s.filter fun n => H.msg n ≠ none
  obtain ⟨t, ht⟩ := m
  have ne : f.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨hs t ht, ht⟩⟩
  exact ⟨f.max' ne, (Finset.mem_filter.mp (f.max'_mem ne)).2,
    fun j hj => f.le_max' j (Finset.mem_filter.mpr ⟨hs j hj, hj⟩)⟩

private theorem stretched {f : ℕ → ℕ} (mono : StrictMono f) {t n : ℕ} (le : t ≤ n)
    (more : t < f t) : n < f n := by
  induction n, le using Nat.le_induction with
  | base => exact more
  | succ n _ ih => exact (Nat.succ_le_of_lt ih).trans_lt (mono (Nat.lt_succ_self n))

private theorem written (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (st : (raW A V).Step (storeThen τ x v c) h B d k) :
    d = c ∧ ∃ t, U.ts x < t ∧ H.msg t = none ∧
      k.val.val τ = some (.view (U.set x t)) ∧ k.val.val x = some (.hist (H.add t (v, U.set x t))) := by
  obtain ⟨_, eq, ne, _, _, _, _, a, hx, ⟨_, _, t, rfl, rfl, lt, free, rfl, rfl⟩, out⟩ := write_inv st
  cases key.symm.trans a
  cases hist.symm.trans hx
  rw [out]
  exact ⟨eq, t, lt, free, Store.put_val_self .., by rw [Store.put_val_ne _ _ ne.symm, Store.put_val_self]⟩

private theorem enabledTwo (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H)) :
    ¬ (raW A V).Faults (storeThen τ x b (storeThen τ x v (Tree.ret ()))) h := by
  intro bad
  rcases faults_node bad with e | ⟨_, _, _, s, tail⟩
  · exact sub_step_ne_none.mpr (write_ne_none_iff.mpr ⟨_, _, key, hist⟩) e
  obtain ⟨rfl, _, _, _, a, hx⟩ := written key hist s
  rcases faults_node tail with e | ⟨_, _, _, st, last⟩
  · exact sub_step_ne_none.mpr (write_ne_none_iff.mpr ⟨_, _, a, hx⟩) e
  rw [(write_inv st).2.1] at last
  exact (raW A V).not_faults_ret last

private theorem exitAt (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    {t : ℕ} (lt : U.ts x < t) (free : H.msg t = none) (v : V) :
    ∃ k, (raW A V).Exits (storeThen τ x v (Tree.ret ())) h ∅ () k ∧
      k.val.val τ = some (.view (U.set x t)) ∧ k.val.val x = some (.hist (H.add t (v, U.set x t))) := by
  have ne : τ ≠ x := by rintro rfl; rw [key] at hist; cases hist
  let T := U.set x t
  let w := (h.val.put x (some (.hist (H.add t (v, T))))).put τ (some (.view T))
  have out : Out τ x (writeF x v) h.val () w :=
    ⟨ne, _, _, _, _, key, hist, ⟨U, H, t, rfl, rfl, lt, free, rfl, rfl⟩, rfl⟩
  let k : WStore A V := ⟨w, h.wf.write out⟩
  have st := write_step (k := k) (Tree.finSupp_ret ()) out
  refine ⟨k, Exits.step_empty st (.ret ..), Store.put_val_self .., ?_⟩
  simp [k, w, T, Store.put_val, ne.symm]

/-- No payload assumption is needed for necessity. Even an embedding
chosen after the run cannot hide an interior writable hole. -/
theorem eliminate_write_requires_appends (key : h.val.val τ = some (.view U))
    (hist : h.val.val x = some (.hist H))
    (ref : LogRefAt true (storeThen τ x v (Tree.ret ())) (storeThen τ x b (storeThen τ x v (Tree.ret ()))) h) :
    Appends h.val τ x := by
  classical
  refine ⟨U, H, key, hist, fun t lt free i hit => ?_⟩
  by_contra bad
  obtain ⟨n, last, greatest⟩ := lastExists ⟨i, hit⟩
  have ex : ∃ t, U.ts x < t ∧ H.msg t = none := ⟨t, lt, free⟩
  let r := Nat.find ex
  have min : ∀ j, U.ts x < j → H.msg j = none → r ≤ j :=
    fun j a b => Nat.find_min' ex ⟨a, b⟩
  have choice : U.ts x < r ∧ H.msg r = none := Nat.find_spec ex
  have rn : r < n := by
    have l := min t lt free
    have g := greatest i hit
    have ne : r ≠ n := fun e => last (e ▸ choice.2)
    omega
  obtain ⟨k, e, a, hx⟩ := exitAt key hist choice.1 choice.2 v
  have inc := (ref.resolve_left (enabledTwo key hist)).2.1
  obtain ⟨_, ⟨_, _, _, run, rfl⟩, rel⟩ := inc _ ⟨∅, (), k, e, rfl⟩
  obtain ⟨m, eq, C, _, tr⟩ := logOrder_rep rel
  have same := (Prod.mk.inj (Res.mk_empty_eq eq.symm)).2
  obtain ⟨_, _, _, _, s, tail, _⟩ := exits_node run
  obtain ⟨rfl, p, lp, fp, a₁, hx₁⟩ := written key hist s
  obtain ⟨_, _, _, _, st, fin, _⟩ := exits_node tail
  obtain ⟨rfl, q, pq, _, a₂, hx₂⟩ := written a₁ hx₁ st
  rw [View.set_ts_self] at pq
  rw [← ((raW A V).exits_ret_iff.mp fin).2.2, same] at a₂ hx₂
  obtain ⟨_, view, behind, _⟩ := tracks_view tr a
  cases view.symm.trans a₂
  have ahead : q ≤ C.time x r := by simpa using (behind x).1
  have nr : n < C.time x n := stretched (C.strict x) rn.le ((min p lp fp).trans_lt (pq.trans_le ahead))
  have qn : q < C.time x n := ahead.trans_lt (C.strict x rn)
  obtain ⟨_, older, order⟩ := tracks_hist tr hx
  cases older.symm.trans hx₂
  obtain ⟨⟨z, M⟩, old⟩ := Option.ne_none_iff_exists'.mp last
  have message : (H.add r (v, U.set x r)).msg n = some (z, M) := by
    rw [Hist.add_msg_ne _ _ rn.ne', old]
  obtain ⟨_, found, _⟩ := order.hit message
  rw [Hist.add_msg_ne _ _ qn.ne', Hist.add_msg_ne _ _ (pq.trans qn).ne'] at found
  exact nr.not_ge (greatest _ (by rw [found]; exact Option.some_ne_none _))

/-- On enabled keys and under the payload support condition, the
absence of interior writable holes exactly characterizes the rewrite. -/
theorem eliminate_write_iff (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (names : supp (𝔸 := A) b ⊆ insert x (supp v)) :
    LogRefAt true (storeThen τ x v (Tree.ret ())) (storeThen τ x b (storeThen τ x v (Tree.ret ()))) h ↔
      Appends h.val τ x := by
  exact ⟨eliminate_write_requires_appends key hist,
    fun a => replay_log (eliminate_write (Tree.finSupp_ret ()) a names)⟩

/-- A writer at zero with just two messages, at zero and n. It is stale
in all cases. Even identical payloads permit deletion exactly when n = 1. -/
theorem stale_overwrite_example (τ x : A) (ne : τ ≠ x) (v : V) (n : ℕ) (pos : 0 < n) :
    ∃ (h : WStore A V) (H : Hist A V),
      h.val.val τ = some (.view View.zero) ∧ h.val.val x = some (.hist H) ∧ H.Last n ∧
      Downward h.val ∧ Stamped h.val ∧ ¬ AtLast h.val τ x ∧
      (LogRefAt true (storeThen τ x v (Tree.ret ())) (storeThen τ x v (storeThen τ x v (Tree.ret ()))) h ↔
        n = 1) := by
  let Z : View A := View.zero
  let M := Z.set x n
  let H := ((Hist.empty : Hist A V).add 0 (v, Z)).add n (v, M)
  let w := (Store.empty.put x (some (.hist H))).put τ (some (.view Z))
  have key : w.val τ = some (.view Z) := Store.put_val_self ..
  have hist : w.val x = some (.hist H) := by simp [w, Store.put_val, ne.symm]
  have zero : H.msg 0 = some (v, Z) := by simp [H, Hist.add_msg, pos.ne]
  have top : H.msg n = some (v, M) := by simp [H]
  have vacant {i : ℕ} (i0 : i ≠ 0) (iN : i ≠ n) : H.msg i = none := by
    simp [H, Hist.add_msg, Hist.empty, i0, iN]
  have last : H.Last n := by
    refine ⟨by rw [top]; exact Option.some_ne_none _, fun t msg => ?_⟩
    by_contra gt
    exact msg (vacant (by omega) (by omega))
  have cell {a c} (e : w.val a = some c) : c = .view Z ∨ a = x ∧ c = .hist H := by
    by_cases ha : a = τ
    · subst a; exact .inl (Option.some.inj (e.symm.trans key))
    by_cases hx : a = x
    · subst a; exact .inr ⟨rfl, Option.some.inj (e.symm.trans hist)⟩
    simp [w, Store.put_val, ha, hx] at e
  have stamp : Stamped w := by
    intro a K t b Q k m
    rcases cell k with bad | ⟨eq, same⟩
    · cases bad
    subst a
    cases same
    by_cases t0 : t = 0
    · subst t; cases zero.symm.trans m; rfl
    by_cases tn : t = n
    · subst t; cases top.symm.trans m; simp [M]
    rw [vacant t0 tn] at m; cases m
  have points {a c U} (key : w.val a = some c) (hv : c.HasView U)
      {y K} (k : w.val y = some (.hist K)) : ∃ b, K.msg (U.ts y) = some (b, U) := by
    rcases cell k with bad | ⟨eq, same⟩
    · cases bad
    subst y
    cases same
    rcases cell key with rfl | ⟨eq, rfl⟩
    · cases hv; exact ⟨v, zero⟩
    obtain ⟨t, b, hit⟩ := hv
    exact ⟨b, by rw [stamp _ _ _ _ _ hist hit, hit]⟩
  have wf : WF w := by
    intro a c U key hv y K k
    obtain ⟨_, hit⟩ := points key hv k
    rw [hit]; exact Option.some_ne_none _
  have down : Downward w := by
    intro a c U key hv y K b Q k m
    obtain ⟨_, hit⟩ := points key hv k
    cases hit.symm.trans m
    exact fun _ => le_rfl
  let h : WStore A V := ⟨w, wf⟩
  refine ⟨h, H, key, hist, last, down, stamp, ?_, ?_⟩
  · rintro ⟨_, _, a, b, mx⟩
    cases key.symm.trans a
    cases hist.symm.trans b
    exact pos.not_ge (mx.2 n last.1)
  rw [eliminate_write_iff (h := h) key hist (Finset.subset_insert ..)]
  constructor
  · rintro ⟨_, _, a, b, ok⟩
    cases key.symm.trans a
    cases hist.symm.trans b
    by_contra notOne
    have bad := ok 1 (Nat.zero_lt_succ _) (vacant (by decide) (Ne.symm notOne)) n last.1
    omega
  · intro one
    refine ⟨Z, H, key, hist, fun t lt free j msg => ?_⟩
    have hi := last.2 _ msg
    have diff : t ≠ n := fun e => last.1 (e ▸ free)
    omega

end Silmaril.Proofs.SSA.RAMovingFrame
