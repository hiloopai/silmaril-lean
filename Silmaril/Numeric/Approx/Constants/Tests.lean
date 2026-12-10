module

import Silmaril.Numeric.Approx.Constants.Thms
import Silmaril.Numeric.Approx.Witness.Defs

/-! # Concrete encodings, intended real values, and refusal at cell boundaries -/

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Constants
open Silmaril.Numeric.Ieee754

private def all : List Constant := [.e, .pi, .tau, .halfPi, .sqrt2]

example : all.map (fun c => c.f32.bits.toNat) =
    [0x402df854, 0x40490fdb, 0x40c90fdb, 0x3fc90fdb, 0x3fb504f3] := by decide +kernel

example : all.map (fun c => c.f64.bits.toNat) =
    [0x4005bf0a8b145769, 0x400921fb54442d18, 0x401921fb54442d18,
     0x3ff921fb54442d18, 0x3ff6a09e667f3bcd] := by decide +kernel

example : NearestValue Real.pi Constant.pi.f32 (13176795 / 4194304) := by
  have h : Constant.pi.bounds.magnitude .binary32 = 13176795 / 4194304 := by decide +kernel
  exact h ▸ Constant.pi.f32_spec

example : NearestValue (Real.exp 1) Constant.e.f64 (6121026514868073 / 2251799813685248) := by
  have h : Constant.e.bounds.magnitude .binary64 = 6121026514868073 / 2251799813685248 :=
    by decide +kernel
  exact h ▸ Constant.e.f64_spec

example : |(Constant.pi.bounds.magnitude .binary64 : ℝ) - Real.pi| < (2 : ℝ) ^ (-52 : ℤ) :=
  Constant.pi.binary_error (f := .binary64) (by simp [binaryFormats])

example : symbolicValue (Witness.mk Constant.sqrt2.f64 Constant.sqrt2) =
    Value.finite (Real.sqrt 2) := rfl

example : Value.finite (2 * Real.pi) ∈ enclose (Constant.tau.ball Constant.tau.bounds.midpoint) :=
  Constant.tau.mem_ball _

example : Constant.pi.bounds.binary? .binary128 =
    some ⟨0x4000921fb54442d18469898cc51701b8⟩ := by decide +kernel

example : Constant.pi.extended80.toBits = 0x4000c90fdaa22168c235#80 := by decide +kernel

example : (Constant.pi.decimal .decimal128).datum =
    .fin false (3141592653589793238462643383279503 / 10 ^ 33) := by decide +kernel

private def q4_12 : FixedPoint.Format := ⟨.i16, 12, by decide⟩

private def coefficient : Constant → Int
  | .e => 11134
  | .pi => 12868
  | .tau => 25736
  | .halfPi => 6434
  | .sqrt2 => 5793

private def word (c : Constant) := FixedPoint.Number.ofRawWrapping q4_12 (coefficient c)

example (c : Constant) : (word c).raw = coefficient c := by cases c <;> decide +kernel

private theorem checked (c : Constant) : FixedCorrect c.real (word c) :=
  Interval.fixed_spec c.contains (by cases c <;> decide +kernel)

example : |(word .pi).toReal - Real.pi| < 1 / 8192 := by
  have h : (q4_12.step : ℝ) / 2 = 1 / 8192 := by norm_num [FixedPoint.Format.step, q4_12]
  exact h ▸ (checked .pi).error

example (c : Constant) : c.bounds.fixed? .q1_15 = none := by cases c <;> decide +kernel

-- Both endpoints tie to the even coefficient. A cell with an odd
-- coefficient needs tighter endpoints. Straddling a tie also fails.
example : ((Interval.mk (-5 / 8192) (-3 / 8192)).fixed? q4_12).map (·.raw) = some (-2) ∧
    (Interval.mk (1 / 8192) (3 / 8192)).fixed? q4_12 = none ∧
    (Interval.mk 0 (1 / 4096)).fixed? q4_12 = none := by decide +kernel

-- At 1 the lower gap is half the upper gap. Both midpoints tie to 1.
example : (Interval.mk (1 - 1 / 4096) (1 + 1 / 2048)).binary? .binary16 = some ⟨0x3c00⟩ ∧
    (Interval.mk 1 (1 + 1 / 1024)).binary? .binary16 = none := by decide +kernel

example : (Interval.mk 2 2).binary? .binary32 = none ∧
    (Interval.mk (-1) 0).binary? .binary32 = none ∧
    (Interval.mk 65504 65505).binary? .binary16 = none := by decide +kernel
