module

public import Silmaril.Numeric.Expansion.Defs
import Mathlib.Tactic.Linarith

/-! Conservation, length bounds and the accumulated rounding error. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion

open Silmaril.Numeric.Expansion

variable {α : Type} {o : Ops α} {xs ys zs : List α} {a : α}

theorem emit_value (o : Ops α) (x : α) (xs : List α) :
    value o (emit o x xs) = o.val x + value o xs := by
  unfold emit
  split <;> simp_all [value]

private theorem emit_length (o : Ops α) (x : α) (xs : List α) :
    (emit o x xs).length ≤ xs.length + 1 := by
  unfold emit
  split <;> simp

theorem map_neg_value (neg : α → α) (hn : ∀ x, o.val (neg x) = -o.val x) (xs : List α) :
    value o (xs.map neg) = -value o xs := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih => simp [value, hn, ih, neg_add_rev, add_comm]

theorem grow_value (s : SumExact o) (h : grow? o xs a = some zs) :
    value o zs = value o xs + o.val a := by
  induction xs generalizing a zs with
  | nil => cases h; simp [emit_value, value]
  | cons x xs ih =>
    obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    rw [emit_value, ih hs, value]
    linarith only [s _ _ _ hp]

theorem grow_length (h : grow? o xs a = some zs) : zs.length ≤ xs.length + 1 := by
  induction xs generalizing a zs with
  | nil => cases h; exact emit_length o a []
  | cons x xs ih =>
    obtain ⟨p, _, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    exact (emit_length o p.lo ts).trans (Nat.succ_le_succ (ih hs))

theorem sum_value (s : SumExact o) (h : sum? o xs ys = some zs) :
    value o zs = value o xs + value o ys := by
  induction ys generalizing xs with
  | nil => cases h; simp [value]
  | cons y ys ih =>
    obtain ⟨ts, ht, hz⟩ := Option.bind_eq_some_iff.mp h
    rw [ih hz, grow_value s ht, value, add_assoc]

theorem sum_length (h : sum? o xs ys = some zs) : zs.length ≤ xs.length + ys.length := by
  induction ys generalizing xs with
  | nil => cases h; simp
  | cons y ys ih =>
    obtain ⟨ts, ht, hz⟩ := Option.bind_eq_some_iff.mp h
    have := ih hz
    have := grow_length ht
    simp only [List.length_cons]
    omega

private theorem components_value (m : ProductExact o) (h : components? o a xs = some zs) :
    value o zs = value o xs * o.val a := by
  induction xs generalizing zs with
  | nil => cases h; simp [value]
  | cons x xs ih =>
    obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    simp only [value, ih hs, add_mul]
    linarith only [m _ _ _ hp]

private theorem components_length (h : components? o a xs = some zs) :
    zs.length = 2 * xs.length := by
  induction xs generalizing zs with
  | nil => cases h; rfl
  | cons x xs ih =>
    obtain ⟨p, _, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    simp only [List.length_cons, ih hs]
    omega

theorem scale_value (s : SumExact o) (m : ProductExact o) (h : scale? o xs a = some zs) :
    value o zs = value o xs * o.val a := by
  obtain ⟨ts, ht, hz⟩ := Option.bind_eq_some_iff.mp h
  rw [sum_value s hz, value, zero_add, components_value m ht]

theorem scale_length (h : scale? o xs a = some zs) : zs.length ≤ 2 * xs.length := by
  obtain ⟨ts, ht, hz⟩ := Option.bind_eq_some_iff.mp h
  simpa [components_length ht] using sum_length hz

theorem product_value (s : SumExact o) (m : ProductExact o) (h : product? o xs ys = some zs) :
    value o zs = value o xs * value o ys := by
  induction ys generalizing zs with
  | nil => cases h; simp [value]
  | cons y ys ih =>
    obtain ⟨row, hr, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, hz⟩ := Option.bind_eq_some_iff.mp ht
    rw [sum_value s hz, ih hs, scale_value s m hr, value, mul_add, add_comm]

theorem product_length (h : product? o xs ys = some zs) :
    zs.length ≤ 2 * xs.length * ys.length := by
  induction ys generalizing zs with
  | nil => cases h; simp
  | cons y ys ih =>
    obtain ⟨row, hr, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, hz⟩ := Option.bind_eq_some_iff.mp ht
    rw [List.length_cons, Nat.mul_succ]
    exact (sum_length hz).trans (Nat.add_le_add (ih hs) (scale_length hr))

private theorem down_value (s : SumExact o) {q : α} (h : down? o a xs = some (q, zs)) :
    o.val q + value o zs = o.val a + value o xs := by
  induction xs generalizing a q zs with
  | nil => cases h; rfl
  | cons x xs ih =>
    obtain ⟨⟨t, ts⟩, ht, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, he⟩ := Option.bind_eq_some_iff.mp hr
    have hv := ih ht
    have heq := s _ _ _ hp
    dsimp at he
    split at he <;> cases he <;> simp only [value] <;> linarith

private theorem down_length {q : α} (h : down? o a xs = some (q, zs)) :
    zs.length ≤ xs.length := by
  induction xs generalizing a q zs with
  | nil => cases h; simp
  | cons x xs ih =>
    obtain ⟨⟨t, ts⟩, ht, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, _, he⟩ := Option.bind_eq_some_iff.mp hr
    have := ih ht
    dsimp at he
    split at he <;> cases he <;> simp only [List.length_cons] <;> omega

theorem compress_value (s : SumExact o) (h : compress? o xs = some zs) :
    value o zs = value o xs := by
  cases xs with
  | nil => cases h; rfl
  | cons x xs =>
    obtain ⟨⟨q, ts⟩, ht, hz⟩ := Option.bind_eq_some_iff.mp h
    rw [sum_value s hz, emit_value, value, add_zero, down_value s ht, value]

theorem compress_length (h : compress? o xs = some zs) : zs.length ≤ xs.length := by
  cases xs with
  | nil => cases h; simp
  | cons x xs =>
    obtain ⟨⟨q, ts⟩, ht, hz⟩ := Option.bind_eq_some_iff.mp h
    have := sum_length hz
    have := down_length ht
    have := emit_length o q []
    simp only [List.length_nil, List.length_cons] at *
    omega

private theorem estimateFrom_error (s : SumExact o) {q : α} {r : ℚ}
    (h : estimateFrom? o a xs = some (q, r)) :
    |o.val a + value o xs - o.val q| ≤ r := by
  induction xs generalizing a q r with
  | nil => cases h; simp [value]
  | cons x xs ih =>
    obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨t, u⟩, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    rw [value, abs_le]
    obtain ⟨hl, hu⟩ := abs_le.mp (ih hs)
    have heq := s _ _ _ hp
    constructor <;> linarith [le_abs_self (o.val p.lo), neg_abs_le (o.val p.lo)]

theorem estimate_error (s : SumExact o) (z : o.val o.zero = 0) {q : α} {r : ℚ}
    (h : estimate? o xs = some (q, r)) : |value o xs - o.val q| ≤ r := by
  cases xs with
  | nil => cases h; simp [value, z]
  | cons x xs => exact estimateFrom_error s h

theorem estimate_sign (s : SumExact o) (z : o.val o.zero = 0) {q : α} {r : ℚ}
    (h : estimate? o xs = some (q, r)) :
    (r < o.val q → 0 < value o xs) ∧ (o.val q < -r → value o xs < 0) := by
  obtain ⟨hl, hu⟩ := abs_le.mp (estimate_error s z h)
  constructor <;> intro hq <;> linarith

end Silmaril.Proofs.Numeric.Expansion
