module

public import Silmaril.Numeric.Unum.TypeI.Defs
import Silmaril.Numeric.Exact.Thms
import Mathlib.Tactic.Ring

/-! The far endpoint is one step larger, including across a fraction carry. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeI

open Silmaril.Numeric.Unum.TypeI Word
open Silmaril.Numeric.Exact.Dyadic (toRat_ofScaled)

theorem far_eq {E : Env} (x : Word E) :
    x.far.toRat = x.near.toRat + 2 ^ scale x.w x.t x.exp := by
  have h : coefficient x.t x.exp (x.frac + 1) = coefficient x.t x.exp x.frac + 1 := by
    unfold coefficient
    split <;> omega
  simp only [near, far, magnitude, toRat_ofScaled, h, Int.cast_natCast,
    Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one, add_mul, one_mul]

theorem carry (w t e : Nat) : magnitude w t e (2 ^ t) = magnitude w t (e + 1) 0 := by
  apply Dyadic.toRat_inj.mp
  simp only [magnitude, toRat_ofScaled, Int.cast_natCast]
  by_cases hz : e = 0
  · subst e
    simp [coefficient, scale]
  · have hs : scale w t (e + 1) = scale w t e + 1 := by unfold scale; omega
    rw [hs, zpow_add_one₀ (by decide : (2 : ℚ) ≠ 0)]
    simp only [coefficient, hz, Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero, Nat.cast_add]
    ring

theorem gap_successor {E : Env} (x : Word E) (h : x.kind = .gap) :
    ∃ y : Word E, y.w = x.w ∧ y.t = x.t ∧ y.sign = x.sign ∧
      y.exp * 2 ^ y.t + y.frac = x.exp * 2 ^ x.t + x.frac + 1 ∧
      y.kind = .point ∧ y.near = x.far := by
  have he := x.he
  have hf := x.hf
  have ht : 2 ≤ 2 ^ x.t := Nat.pow_le_pow_right (n := 2) (by decide) x.ht.1
  have bound : x.exp = 2 ^ x.w - 1 →
      x.frac + 1 < 2 ^ x.t ∧
      (x.w = 2 ^ E.es ∧ x.t = 2 ^ E.fs → x.frac + 1 < 2 ^ x.t - 1) := by
    intro hm
    unfold kind at h
    split_ifs at h <;> grind
  by_cases hc : x.frac + 1 = 2 ^ x.t
  · have hnext : x.exp + 1 < 2 ^ x.w := by grind
    refine ⟨{x with exp := x.exp + 1, frac := 0, ubit := false, he := hnext,
                    hf := Nat.two_pow_pos _}, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [Nat.add_mul, Nat.one_mul, Nat.add_zero, Nat.add_assoc, hc]
    · simp [kind, show 0 ≠ 2 ^ x.t - 1 by omega]
    · simp only [near, far, hc, carry]
  · refine ⟨{x with frac := x.frac + 1, ubit := false, hf := by omega},
      rfl, rfl, rfl, (Nat.add_assoc ..).symm, ?_, rfl⟩
    simp only [kind, Bool.false_eq_true, ↓reduceIte]
    split <;> grind

end Silmaril.Proofs.Numeric.Unum.TypeI
