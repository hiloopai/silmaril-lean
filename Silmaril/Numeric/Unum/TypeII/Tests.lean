module

import Silmaril.Numeric.Unum.TypeII.Thms

/-! Kernel checks of Figures 2, 5 and 8 of Gustafson's Type II proposal. -/

open Silmaril.Numeric.Unum.TypeII Silmaril.Numeric.Approx

private def two : Env ℚ 0 where
  u := Fin.elim0
  first i := Fin.elim0 i
  increasing i := Fin.elim0 i

private def three : Env ℚ 1 where
  u _ := 1
  first _ _ := rfl
  increasing i j h := by
    have hj : j.val < 1 := j.isLt
    change i.val < j.val at h
    omega

private def four (a : ℚ) (ha : 1 < a) : Env ℚ 2 where
  u i := if i.val = 0 then 1 else a
  first i h := by simp [h]
  increasing i j h := by
    have hj : j.val < 2 := j.isLt
    change i.val < j.val at h
    simpa [show i.val = 0 by omega, show j.val ≠ 0 by omega] using ha

private def binary := four 2 (by decide +kernel)
private def decimal := four 10 (by decide +kernel)

example : List.ofFn two.decode =
    [.point 0, .above 0, .infinity, .below 0] := by decide +kernel

example : List.ofFn three.decode =
    [.point 0, .between 0 1, .point 1, .above 1,
     .infinity, .below (-1), .point (-1), .between (-1) 0] := by decide +kernel

example : List.ofFn binary.decode =
    [.point 0, .between 0 (1/2), .point (1/2), .between (1/2) 1,
     .point 1, .between 1 2, .point 2, .above 2,
     .infinity, .below (-2), .point (-2), .between (-2) (-1),
     .point (-1), .between (-1) (-1/2), .point (-1/2), .between (-1/2) 0] := by
  decide +kernel

-- Changing only the environment changes both exact points and open cells.
example : decimal.decode (ofBits 0b0010) = .point (1/10) := by decide +kernel
example : decimal.decode (ofBits 0b0101) = .between 1 10 := by decide +kernel
example : binary.decode (next (ofBits 0b1111)) = .point 0 := by decide +kernel

private theorem gap : binary.decode (ofBits 0b0101) = .between 1 2 := by decide +kernel

-- Over the reals this includes irrational members, and excludes both endpoints.
example (x : ℝ) :
    Value.finite x ∈ enclose (binary.decode (ofBits 0b0101)) ↔ 1 < x ∧ x < 2 := by
  rw [gap]
  change (toReal (1 : ℚ) < x ∧ x < toReal (2 : ℚ)) ↔ _
  simp

example : ¬IsPoint (binary.decode (ofBits 0b0101)) := by
  rw [Env.isPoint_rat_iff]
  decide +kernel

example : ¬IsPoint (binary.decode (ofBits 0b1000)) := by
  rw [Env.isPoint_rat_iff]
  decide +kernel

example : IsPoint (binary.decode (ofBits 0b0110)) := by
  rw [Env.isPoint_rat_iff]
  decide +kernel

example : enclose (binary.decode (ofBits 0b1000)) = {Value.negInf, Value.posInf} :=
  Cell.enclose_infinity

/-- info: 'Silmaril.Numeric.Unum.TypeII.Env.partition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Env.partition

/-- info: 'Silmaril.Numeric.Unum.TypeII.Env.decode_real' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Env.decode_real

/-- info: 'Silmaril.Numeric.Unum.TypeII.Env.isPoint_rat_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Env.isPoint_rat_iff
