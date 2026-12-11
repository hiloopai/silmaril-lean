module

import Silmaril.Numeric.Approx.Witness.Thms
meta import Silmaril.Numeric.Approx.Witness.Defs

/-! Arithmetic, casts and comparisons with different approximation and actual carriers. -/

open Silmaril.Numeric.Approx
open Witness

-- Equality of observations cannot decide equality of pairs, even after erasure.
private def a : Witness ℚ ℚ := ⟨1, 1⟩
private def b : Witness ℚ ℚ := ⟨1, 2⟩

example : compare? a.erase b.erase = some .eq := by decide +kernel
example : a.erase ≠ b.erase := by simp [a, b]
example : ¬ ComparisonCorrect a b := by
  rw [comparisonCorrect_iff, show compare? a b = some .eq by decide +kernel]
  change some .eq ≠ compareNum (toValue (1 : ℚ)) (toValue (2 : ℚ))
  rw [← compare?_spec]; decide +kernel

-- An extended approximation can be paired with a plain actual, or vice versa.
private def up : Witness (Extended ℚ) ℝ := ⟨⊤, 0⟩
private def down : Witness ℚ (Extended ℚ) := ⟨0, ⊥⟩
private def nanPair : Witness (General ℚ) (General ℚ) := ⟨.nan, .nan⟩

example : compare? up.erase down.erase = some .gt := by decide +kernel
example : compare? nanPair nanPair = none := rfl
example : error up = ⊤ := rfl
example : error down = ⊤ := rfl
example : error nanPair.erase = ⊤ := by rw [error_erase]; rfl
example : valueError Value.posInf Value.posInf = 0 := rfl
example : valueError Value.negInf Value.negInf = 0 := rfl
example : valueError Value.posInf Value.negInf = ⊤ := rfl
example : valueError (Value.finite 0) .nan = ⊤ := rfl

-- A compiled cast with a noncomputable actual component.
private def casted : ErasedWitness (Extended ℚ) ℝ :=
  ErasedWitness.map Extended.finite (.mk (fun q : ℚ => (q : ℝ)⁻¹)) b.erase

example : casted.reveal.actual = (2 : ℝ)⁻¹ := by simp [casted, b, Witness.map]
#guard compare? casted up.erase == some .lt

private def input : ErasedWitness ℚ ℝ := ⟨1, .mk (1 / 3)⟩
private def output := input + input * input

example : output.approx = 2 := by decide +kernel
#guard output.approx == 2

example (x y z : ℝ) (ex ey ez : ℝ)
    (hx : |1 - x| ≤ ex) (hy : |1 - y| ≤ ey) (hz : |1 - z| ≤ ez) :
    |2 - (x + y * z)| ≤ ex + (ey * |z| + ez) := by
  simpa only [one_mul, one_add_one_eq_two, abs_one, zero_add] using
    add_mul_bound hx hy hz (dm := 0) (p := 1) (by simp) (da := 0) (r := 1 + 1) (by simp)
