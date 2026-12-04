module

public import Silmaril.Prelude.PossibleString.Footprint.Window.Defs
import Silmaril.Prelude.Footprint.Interval.Thms
import Silmaril.Prelude.PossibleString.Footprint.Point.Thms

/-! Proofs for `Silmaril.Prelude.PossibleString.Footprint.Window.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.PossibleString.FootprintWindow

open Silmaril.PossibleString Silmaril.PossibleString.Footprint Silmaril.Footprint Silmaril.Interval

universe u

variable {α : Type u} {p q : Point α} {s : Footprint} {w : Window α}

theorem ofWindow_singletonWindow' (j : Nat) (x : α) : ofWindow (singletonWindow j x) = single j := by
  ext i
  constructor
  · rintro ⟨k, rfl, -⟩
    show j + k.1 = j
    rw [Fin.val_eq_zero k, Nat.add_zero]
  · rintro rfl
    exact ⟨⟨0, Nat.one_pos⟩, Nat.add_zero _, Set.singleton_nonempty x⟩

theorem ofWindow_pointWindow' (p : Point α) (start length : Nat) :
    ofWindow (pointWindow p start length) = ofSupport p ⊓ ofInterval ⟨start, start + length⟩ := by
  ext i
  constructor
  · rintro ⟨j, rfl, hj⟩
    exact ⟨hj, Nat.le_add_right _ _, Nat.add_lt_add_left j.2 _⟩
  · rintro ⟨hi, hlo, hhi⟩
    change start ≤ i at hlo
    change i < start + length at hhi
    refine ⟨⟨i - start, show i - start < length by omega⟩, ?_, ?_⟩
    · show start + (i - start) = i
      omega
    · show (p (start + (i - start))).Nonempty
      rwa [Nat.add_sub_cancel' hlo]

theorem ofWindow_clipWindow' (s : Footprint) (w : Window α) :
    ofWindow (clipWindow s w) = s ⊓ ofWindow w := by
  ext i
  constructor
  · rintro ⟨j, rfl, x, hs, hx⟩
    exact ⟨hs, j, rfl, x, hx⟩
  · rintro ⟨hs, j, rfl, x, hx⟩
    exact ⟨j, rfl, x, hs, hx⟩

theorem pointWindow_restrict' (s : Footprint) (p : Point α) (start length : Nat) :
    pointWindow (restrict s.cells p) start length = clipWindow s (pointWindow p start length) := by
  simp only [pointWindow, clipWindow]
  congr 1
  funext j
  ext x
  by_cases h : start + j.1 ∈ s
  · simp [restrict_apply_of_mem h, Window.coord, h]
  · simp [restrict_apply_of_not_mem h, Window.coord, h]

theorem observes_restrict_iff' : Observes (restrict s.cells p) w ↔ Observes p w ∧ ofWindow w ≤ s := by
  constructor
  · intro h
    refine ⟨fun j => (h j).trans (restrict_le s p _), ?_⟩
    rintro _ ⟨j, rfl, x, hx⟩
    by_contra hs
    have := h j hx
    rw [restrict_apply_of_not_mem hs] at this
    exact this
  · rintro ⟨h, hs⟩ j x hx
    rw [restrict_apply_of_mem (hs ⟨j, rfl, x, hx⟩)]
    exact h j hx

theorem pointWindow_congr' {start length : Nat}
    (h : AgreeOn (ofInterval ⟨start, start + length⟩).cells p q) :
    pointWindow p start length = pointWindow q start length := by
  simp only [pointWindow]
  congr 1
  funext j
  exact h _ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.2 _⟩

theorem ofStridedWindow_strideWindow' (p : Point α) (start stride length : Nat) :
    ofStridedWindow (strideWindow p start stride length) =
      ofSupport p ⊓ declaredStrided (strideWindow p start stride length) := by
  ext i
  constructor
  · rintro ⟨j, rfl, hj⟩
    exact ⟨hj, j, rfl⟩
  · rintro ⟨hi, j, rfl⟩
    exact ⟨j, rfl, hi⟩

theorem declaredStrided_strideWindow_zero' (p : Point α) (start length : Nat) (h : 0 < length) :
    declaredStrided (strideWindow p start 0 length) = single start := by
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    show start + 0 * j.1 = start
    rw [Nat.zero_mul, Nat.add_zero]
  · intro hi
    refine ⟨⟨0, h⟩, ?_⟩
    show start + 0 * 0 = i
    rw [Nat.zero_mul, Nat.add_zero]
    exact (hi : i = start).symm

end Silmaril.Proofs.Prelude.PossibleString.FootprintWindow
