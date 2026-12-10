module

public import Silmaril.Numeric.Expansion.Linear.Defs
import Silmaril.Numeric.Expansion.Thms
import Mathlib.Tactic.Linarith

/-! Exact value and length of the linear passes before shape verification. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear

open Silmaril.Numeric.Expansion Silmaril.Numeric.Expansion.Linear

variable {α : Type} {o : Ops α} {f : Fast α} {b : Bands α}
variable {xs ys zs : List α} {a x y : α} {p : Pair α}

theorem call_iff : call? o f x y = some p ↔ |o.val y| ≤ |o.val x| ∧ f x y = some p := by
  simp [call?]

theorem fastTwoSum_exact {add sub : α → α → Option α}
    (diff : ∀ x y h v l, |o.val y| ≤ |o.val x| → add x y = some h →
      sub h x = some v → sub y v = some l →
      o.val v = o.val h - o.val x ∧ o.val l = o.val y - o.val v) :
    FastExact o (fastTwoSum? add sub) := by
  intro x y p hxy hp
  obtain ⟨h, hh, ht⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨v, hv, ht⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨l, hl, he⟩ := Option.bind_eq_some_iff.mp ht
  cases he
  obtain ⟨hv', hl'⟩ := diff _ _ _ _ _ hxy hh hv hl
  dsimp
  linarith

theorem down_exact (e : FastExact o f) : SumExact (downOps o f) := by
  intro x y p h
  obtain ⟨hm, hp⟩ := call_iff.mp h
  exact e _ _ _ hm hp

private theorem up_exact (e : FastExact o f) : SumExact (upOps o f) := by
  intro x y p h
  exact (down_exact e y x p h).trans (add_comm _ _)

private theorem emit_length (o : Ops α) (x : α) (xs : List α) :
    (emit o x xs).length ≤ xs.length + 1 := by
  unfold emit
  split <;> simp

private theorem perm_value (o : Ops α) (h : xs.Perm ys) : value o xs = value o ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [value, ih]
  | swap => simp [value, add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem merge_value (o : Ops α) (xs ys : List α) :
    value o (merge o xs ys) = value o xs + value o ys := by
  rw [merge, perm_value o (List.merge_perm_append _)]
  induction xs with
  | nil => simp [value]
  | cons _ _ ih => simp [value, ih, add_assoc]

theorem merge_sorted (hb : Fits o b) (hx : Normal o b xs) (hy : Normal o b ys) :
    (merge o xs ys).Pairwise (fun x y => |o.val x| ≤ |o.val y|) := by
  let le := fun x y => decide (|o.val x| ≤ |o.val y|)
  have trans : ∀ x y z, le x y → le y z → le x z := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ h g => h.trans g
  have total : ∀ x y, le x y || le y x := by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have sorted (ts : List α) (ht : Normal o b ts) : ts.Pairwise (fun x y => le x y) :=
    (normal_order hb ht).imp (fun h => decide_eq_true h.le)
  simpa only [merge, le, decide_eq_true_eq] using
    List.pairwise_merge trans total xs ys (sorted xs hx) (sorted ys hy)

private theorem accumulate_value (s : SumExact o) (e : FastExact o f)
    (h : accumulate? o f xs = some zs) : value o zs = value o xs := by
  match xs with
  | [] => cases h; rfl
  | [_] => cases h; simp [value, emit_value]
  | x :: y :: xs =>
    obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    rw [emit_value, grow_value s hs, value, value]
    have hv := down_exact e _ _ _ hp
    dsimp [downOps] at hv
    linarith

private theorem accumulate_length (h : accumulate? o f xs = some zs) :
    zs.length ≤ xs.length := by
  match xs with
  | [] => cases h; simp
  | [x] => cases h; exact emit_length o x []
  | x :: y :: xs =>
    obtain ⟨p, _, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    exact (emit_length o p.lo ts).trans (Nat.succ_le_succ (grow_length hs))

theorem fastSumRaw_value (s : SumExact o) (e : FastExact o f)
    (h : fastSumRaw? o f xs ys = some zs) : value o zs = value o xs + value o ys := by
  exact (accumulate_value s e h).trans (merge_value o xs ys)

theorem fastSumRaw_length (h : fastSumRaw? o f xs ys = some zs) :
    zs.length ≤ xs.length + ys.length := by
  simpa [merge] using accumulate_length h

private theorem scaleFrom_value (s : SumExact o) (m : ProductExact o) (e : FastExact o f)
    {q : α} (h : scaleFrom? o f a q xs = some zs) :
    value o zs = o.val q + value o xs * o.val a := by
  induction xs generalizing q zs with
  | nil => cases h; simp [value, emit_value]
  | cons x xs ih =>
    obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, hs, ht⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨ts, hr, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    rw [emit_value, emit_value, ih hr, value, add_mul]
    have hv := down_exact e _ _ _ hu
    dsimp [downOps] at hv
    linarith only [hv, s _ _ _ hs, m _ _ _ hp]

private theorem scaleFrom_length {q : α} (h : scaleFrom? o f a q xs = some zs) :
    zs.length ≤ 2 * xs.length + 1 := by
  induction xs generalizing q zs with
  | nil => cases h; exact emit_length o q []
  | cons x xs ih =>
    obtain ⟨p, _, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, _, ht⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨u, _, ht⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨ts, hr, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    have := ih hr
    have := emit_length o u.lo ts
    have := emit_length o t.lo (emit o u.lo ts)
    simp only [List.length_cons]
    omega

theorem scaleRaw_value (s : SumExact o) (m : ProductExact o) (e : FastExact o f)
    (h : scaleRaw? o f xs a = some zs) : value o zs = value o xs * o.val a := by
  cases xs with
  | nil => cases h; simp [value]
  | cons x xs =>
    obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hr, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    rw [emit_value, scaleFrom_value s m e hr, value, add_mul]
    linarith only [m _ _ _ hp]

theorem scaleRaw_length (h : scaleRaw? o f xs a = some zs) : zs.length ≤ 2 * xs.length := by
  cases xs with
  | nil => cases h; simp
  | cons x xs =>
    obtain ⟨p, _, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hr, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    have := scaleFrom_length hr
    have := emit_length o p.lo ts
    simp only [List.length_cons]
    omega

private theorem down_value (e : FastExact o f) {q : α}
    (h : down? (downOps o f) x xs = some (q, zs)) :
    o.val q + value o zs = value o (x :: xs) := by
  induction xs generalizing x q zs with
  | nil => cases h; rfl
  | cons y ys ih =>
    obtain ⟨⟨t, ts⟩, ht, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, he⟩ := Option.bind_eq_some_iff.mp hr
    have hv := ih ht
    have heq := down_exact e _ _ _ hp
    dsimp [downOps] at heq
    dsimp at he
    split at he <;> cases he <;> simp only [value, downOps] at * <;> linarith

private theorem down_length {q : α} (h : down? (downOps o f) x xs = some (q, zs)) :
    zs.length ≤ xs.length := by
  induction xs generalizing x q zs with
  | nil => cases h; simp
  | cons y ys ih =>
    obtain ⟨⟨t, ts⟩, ht, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, _, he⟩ := Option.bind_eq_some_iff.mp hr
    have := ih ht
    dsimp at he
    split at he <;> cases he <;> simp only [List.length_cons] <;> omega

theorem compressRaw_value (e : FastExact o f) (h : compressRaw? o f xs = some zs) :
    value o zs = value o xs := by
  cases xs with
  | nil => cases h; rfl
  | cons x xs =>
    obtain ⟨⟨q, ts⟩, ht, hz⟩ := Option.bind_eq_some_iff.mp h
    have he (ws : List α) : value (upOps o f) ws = value o ws := by
      induction ws with
      | nil => rfl
      | cons _ _ ih => rw [value, value, ih]; rfl
    have hv := grow_value (up_exact e) hz
    rw [he, he] at hv
    change value o zs = value o ts + o.val q at hv
    rw [hv, add_comm, down_value e ht]

theorem compressRaw_length (h : compressRaw? o f xs = some zs) : zs.length ≤ xs.length := by
  cases xs with
  | nil => cases h; simp
  | cons x xs =>
    obtain ⟨⟨q, ts⟩, ht, hz⟩ := Option.bind_eq_some_iff.mp h
    exact (grow_length hz).trans (Nat.succ_le_succ (down_length ht))

end Silmaril.Proofs.Numeric.Expansion.Linear
