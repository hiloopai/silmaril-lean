module

public import Silmaril.Numeric.Expansion.Linear.Defs
import Silmaril.Numeric.Expansion.Thms
import Mathlib.Tactic.Linarith

/-! Neighbor checks decide the all-pairs specification. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear

open Silmaril.Numeric.Expansion Silmaril.Numeric.Expansion.Linear

variable {α : Type} {o : Ops α} {f : Fast α} {b : Bands α}
variable {k : Level} {x y : α} {xs ys zs : List α}

theorem inherits {x y z : α} {k : ℤ} (h : Inherits o b x y z)
    (hx : o.val x ≠ 0 → k ≤ b.low x) (hy : o.val y ≠ 0 → k ≤ b.low y)
    (hn : o.val z ≠ 0) : k ≤ b.low z := by
  rcases h with h | ⟨hx', h⟩ | ⟨hy', h⟩
  · exact (hn h).elim
  · exact (hx hx').trans h
  · exact (hy hy').trans h

private theorem link_le (h : Link b k x y) : b.high x ≤ b.low y :=
  h.elim (fun h => h.le) (fun h => h.1.le)

theorem valid_iff : valid o b k xs = true ↔ Shape o b k xs := by
  induction xs with
  | nil => simp [valid, Shape]
  | cons x xs ih =>
    rw [valid, Shape]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ih]
    cases xs with
    | nil => simp [Shape, isolated]
    | cons y ys =>
      simp only [List.head?_cons, Option.all_some, decide_eq_true_eq, List.forall_mem_cons]
      constructor
      · rintro ⟨⟨⟨⟨hn, hw⟩, hxy⟩, hi⟩, ht⟩
        refine ⟨hn, hw, ⟨hxy, ?_⟩, hi, ht⟩
        intro z hz
        exact Or.inl (((link_le hxy).trans_lt ht.2.1).trans_le (link_le (ht.2.2.1 z hz)))
      · rintro ⟨hn, hw, ⟨hxy, _⟩, hi, ht⟩
        exact ⟨⟨⟨⟨hn, hw⟩, hxy⟩, hi⟩, ht⟩

theorem shape_normal (h : Shape o b k xs) : Normal o b xs := by
  induction xs with
  | nil => exact normal_nil o b
  | cons x xs ih =>
    obtain ⟨hn, _, hl, _, ht⟩ := h
    exact normal_cons.mpr ⟨hn, fun y hy => link_le (hl y hy), ih ht⟩

theorem positive_width (hb : Fits o b) (h : o.val x ≠ 0) : b.low x < b.high x := by
  by_contra! hh
  have hp := zpow_le_zpow_right₀ (by decide : (1 : ℚ) ≤ 2) hh
  linarith only [(hb x h).2.2, hp, abs_pos.mpr h]

theorem normal_shape (hb : Fits o b) (h : Normal o b xs) : Shape o b .normal xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hn, hl, ht⟩ := normal_cons.mp h
    refine ⟨hn, positive_width hb hn, ?_, by simp, ih ht⟩
    intro y hy
    exact (hl y hy).lt_or_eq.imp_right fun he => ⟨he, Or.inl rfl⟩

theorem one_bit (hb : Fits o b) (hn : o.val x ≠ 0) (h : b.high x = b.low x + 1) :
    |o.val x| = 2 ^ b.low x := by
  obtain ⟨_, hl, hu⟩ := hb x hn
  rw [h, zpow_add_one₀ (by decide : (2 : ℚ) ≠ 0)] at hu
  linarith

theorem nonadjacent_strong (h : Shape o b .nonadjacent xs) : Shape o b .strong xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hn, hw, hl, _, ht⟩ := h
    have hs : ∀ y ∈ xs, b.high x < b.low y := by simpa [Link] using hl
    refine ⟨hn, hw, fun y hy => Or.inl (hs y hy), ?_, ih ht⟩
    intro _
    cases xs with
    | nil => rfl
    | cons y ys =>
      cases ys with
      | nil => rfl
      | cons z zs => simp [isolated, (hs y (by simp)).ne]

theorem fastSum_iff :
    fastSum? o f b xs ys = some zs ↔ Shape o b .strong xs ∧ Shape o b .strong ys ∧
      fastSumRaw? o f xs ys = some zs ∧ Shape o b .strong zs := by
  unfold fastSum?
  simp [Option.filter_eq_some_iff, ← valid_iff, and_assoc]

theorem scale_iff {a : α} :
    Silmaril.Numeric.Expansion.Linear.scale? o f b k xs a = some zs ↔
      Shape o b k xs ∧ scaleRaw? o f xs a = some zs ∧ Shape o b k zs := by
  unfold Silmaril.Numeric.Expansion.Linear.scale?
  simp [Option.filter_eq_some_iff, ← valid_iff]

theorem compress_iff :
    Silmaril.Numeric.Expansion.Linear.compress? o f b xs = some zs ↔
      Shape o b .normal xs ∧ compressRaw? o f xs = some zs ∧ Shape o b .nonadjacent zs := by
  unfold Silmaril.Numeric.Expansion.Linear.compress?
  simp [Option.filter_eq_some_iff, ← valid_iff]

end Silmaril.Proofs.Numeric.Expansion.Linear
