module

import Silmaril.Numeric.Approx.Constants.Unum.Thms

/-! # Common posit widths, threshold exceptions and set-valued unum outputs -/

open Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Constants
open Silmaril.Numeric.Unum TypeIII

private def all : List Constant := [.e, .pi, .tau, .halfPi, .sqrt2]

example : all.map (fun c => (c.posit 8).bits.toNat) = [0x4b, 0x4d, 0x55, 0x45, 0x43] :=
  by decide +kernel

example : (Constant.pi.posit 16).bits.toNat = 0x4c91 ∧
    (Constant.pi.posit 32).bits.toNat = 0x4c90fdaa ∧
    (Constant.pi.posit 64).bits.toNat = 0x4c90fdaa22168c23 ∧
    (Constant.pi.posit 128).bits.toNat = 0x4c90fdaa22168c234c4c6628b80dc1cd := by decide +kernel

example : NearestValue Real.pi (Constant.pi.posit 8) (13 / 4) := by
  have h : Posit.valueAt 8 false (Constant.pi.posit 8).bits.toNat = 13 / 4 := by decide +kernel
  exact h ▸ Constant.pi.posit_nearest 8

-- At width three, τ lies above the threshold 4 and below the midpoint 17/2.
private def one : Posit 3 := ⟨2, by decide⟩
private def sixteen : Posit 3 := ⟨3, by decide⟩

example : Posit.threshold 3 false 2 = 4 ∧ sixteen.toRat? = some 16 ∧
    ¬Constant.tau.bounds.PositBest 3 sixteen.bits.toNat := by decide +kernel

example : PositCorrect Constant.tau.bounds (2 * Real.pi) sixteen :=
  Interval.posit_spec Constant.tau.contains (h := by decide) (by decide +kernel)

private theorem tau_nearest : NearestValue (2 * Real.pi) one 1 := by
  have he : Posit.valueAt 3 false one.bits.toNat = 1 := by decide +kernel
  exact he ▸ Interval.posit_nearest Constant.tau.contains one (by decide +kernel)

example : |(1 : ℝ) - 2 * Real.pi| < |16 - 2 * Real.pi| := by
  have hv := (sixteen.toRat?_eq_some 16).mp (by decide +kernel)
  simpa using tau_nearest.best (16 : ℚ) ⟨sixteen, hv⟩ (by norm_num)

-- Excluded endpoints can be thresholds. Straddling a threshold fails.
example : ((Interval.mk 2 8).posit? (n := 4) (by decide)).map (·.bits.toNat) = some 5 ∧
    (Interval.mk 1 3).posit? (n := 4) (by decide) = none := by decide +kernel

-- Standard saturation at minPos can lose to zero.
example : (Interval.mk 0 (1 / 1024)).PositOK 4 1 ∧
    ¬(Interval.mk 0 (1 / 1024)).PositBest 4 1 := by decide +kernel

example : Constant.pi.bounds.posit? (n := 160) (by decide) = none ∧
    Constant.pi.bounds.typeI? ⟨2, 7⟩ = none := by decide +kernel

private def small : TypeI.Env := ⟨1, 1⟩
private def gap := TypeI.Word.ofRat small (13 / 4)

example : gap.kind = .gap ∧ gap.near.toRat = 3 ∧ gap.far.toRat = 7 / 2 ∧
    Constant.pi.bounds.typeI? small = some gap := by decide +kernel

example : Value.finite Real.pi ∈ enclose gap ∧ ¬IsPoint gap := by
  have h := Interval.typeI_spec (i := Constant.pi.bounds) (w := gap) (by decide +kernel)
  exact ⟨h.mem Constant.pi.contains, h.not_point⟩

example : (Constant.tau.bounds.typeI? small).map (·.kind) = some .ray ∧
    ((Interval.mk (-7 / 2) (-3)).typeI? small).map (·.sign) = some true ∧
    (Interval.mk 3 4).typeI? small = none := by decide +kernel

-- The positive table consists of the integers from 1 through 2^(n-1).
private def integers (n : ℕ) : TypeII.Env ℚ n where
  u i := (i.val : ℚ) + 1
  first _ h := by simp [h]
  increasing _ _ h := add_lt_add_left (Nat.cast_lt.mpr h) 1

private def lattice := integers 6
private def piCode : TypeII.Word 6 := TypeII.ofBits 0x45

example : Constant.pi.bounds.typeII? lattice = some piCode ∧
    lattice.decode piCode = .between 3 4 ∧
    (Constant.pi.bounds.typeII? (integers 2)).map (integers 2).decode = some (.above 2) :=
  by decide +kernel

example (c : Constant) : (c.bounds.typeII? lattice).isSome := by cases c <;> decide +kernel

example : Value.finite Real.pi ∈ enclose (lattice.decode piCode) ∧ ¬IsPoint (lattice.decode piCode) := by
  have h := Interval.typeII_spec (i := Constant.pi.bounds) (E := lattice) (w := piCode) (by decide +kernel)
  exact ⟨h.mem Constant.pi.contains, h.not_point⟩

example : (Interval.mk 3 4).typeII? lattice = some piCode ∧
    (Interval.mk 2 4).typeII? lattice = none ∧
    (Interval.mk 3 3).typeII? lattice = none ∧
    ((Interval.mk (-40) (-32)).typeII? lattice).map lattice.decode = some (.below (-32)) :=
  by decide +kernel

example : Constant.pi.bounds.Covered (TypeI.Word.ofRat small Constant.pi.bounds.lo) :=
  Interval.typeI_agree (by decide +kernel) (by decide +kernel)

example : Constant.pi.bounds.Covered (lattice.decode (lattice.encode Constant.pi.bounds.lo)) :=
  Interval.typeII_agree (by decide +kernel) (by decide +kernel)
