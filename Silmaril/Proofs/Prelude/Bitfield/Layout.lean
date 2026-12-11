module

public import Silmaril.Prelude.Bitfield.Defs

public section

namespace Silmaril.Proofs.Prelude.Bitfield

open Silmaril.Bitfield

variable {w k i : Nat} {xs : List Span}

theorem bounds (h : covers w k xs = true) (s : Span) (hs : s ∈ xs) :
    k ≤ s.lo ∧ 0 < s.size ∧ s.lo + s.size ≤ w := by
  induction xs generalizing k with
  | nil => simp at hs
  | cons a as ih =>
    simp only [covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · have := ih h.2 hs
      omega

theorem disjoint (h : covers w k xs = true) (a b : Span)
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    a.lo + a.size ≤ b.lo ∨ b.lo + b.size ≤ a.lo := by
  induction xs generalizing k with
  | nil => simp at ha
  | cons s ss ih =>
    simp only [covers, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · contradiction
    · exact .inl (bounds h.2 b hbTail).1
    · exact .inr (bounds h.2 a haTail).1
    · exact ih h.2 haTail hbTail

theorem contains (h : covers w k xs = true) (lo : k ≤ i) (hi : i < w) :
    ∃ s ∈ xs, s.lo ≤ i ∧ i < s.lo + s.size := by
  induction xs generalizing k with
  | nil => simp [covers] at h; omega
  | cons a as ih =>
    simp only [covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    by_cases inside : i < a.lo + a.size
    · exact ⟨a, by simp, by omega, inside⟩
    · obtain ⟨s, hs, hsi⟩ := ih h.2 (by omega)
      exact ⟨s, List.mem_cons_of_mem _ hs, hsi⟩

end Silmaril.Proofs.Prelude.Bitfield
