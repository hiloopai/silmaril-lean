module

import Silmaril.Numeric.Approx.Witness.IEEEThms
meta import Silmaril.Numeric.Approx.Witness.IEEE

/-! Kernel examples and executable checks of the paired arithmetic. -/

open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

-- Rounding the product separately loses the residual −2⁻⁴⁶.
private def x : ErasedWitness.F32Real := ⟨⟨0xbf800000⟩, .mk (-1)⟩
private def y : ErasedWitness.F32Real := ⟨⟨0x3f800001⟩, .mk (1 + 1 / 2^23)⟩
private def z : ErasedWitness.F32Real := ⟨⟨0x3f7ffffe⟩, .mk (1 - 1 / 2^23)⟩

example : (x + y * z).approx.bits = 0 := by decide +kernel
#guard (x + y * z).approx.bits == 0

private theorem f32Residual : (x + y * z).reveal.actual = -(1 / 2^46) := by
  rw [ErasedWitness.reveal_add, ErasedWitness.reveal_mul]
  change x.actual.out + y.actual.out * z.actual.out = _
  norm_num [x, y, z]

private theorem rounded : toValue (x + y * z) = Value.finite 0 := by
  rw [← GeneralExactView.coherent (κ := ℚ),
    show toGeneralExact (κ := ℚ) (x + y * z) = .num (Extended.finite 0) by decide +kernel]
  simp [Value.finite]

example : Witness.error (x + y * z) = ENNReal.ofReal (1 / 2^46) := by
  have hs : symbolicValue (x + y * z) = Value.finite (-(1 / 2^46)) := congrArg Value.finite f32Residual
  rw [Witness.error, rounded, hs, Witness.valueError_finite]
  norm_num

private def two : ErasedWitness.F64Real := ⟨⟨0x4000000000000000⟩, .mk 2⟩
private def posZero : Witness.F64Real := ⟨⟨0⟩, 0⟩
private def negZero : Witness.F64Real := ⟨⟨0x8000000000000000⟩, 0⟩
private def nan32 : ErasedWitness.F32Real := ⟨⟨0x7fc00001⟩, .mk 0⟩

example : (two * two + two).approx.bits = 0x4018000000000000 := by decide +kernel
example : Witness.compare? negZero posZero = some .eq := by decide +kernel
example : negZero.approx ≠ posZero.approx := by decide +kernel
example : Witness.compare? nan32 two = none := by decide +kernel

-- Binary.addWith has its own NaN policy and retains the invalid-operation flag.
private def snan : ErasedWitness Binary32 ℝ := ⟨⟨0x7f800001#_⟩, .mk 0⟩
private def invalid :=
  ErasedWitness.liftResult (Binary.addWith .nearestTiesToEven) (.mk (· + ·)) snan snan

example : invalid.value.approx.bits = 0x7fc00000#_ ∧ invalid.flags.invalidOperation := by
  decide +kernel

-- Midpoint at single precision. Higher precision delivers the sum exactly.
private def one : ErasedWitness.X87Real :=
  ⟨⟨⟨0x3fff, 0x8000000000000000⟩, by decide +kernel⟩, .mk 1⟩

private def tiny : ErasedWitness.X87Real :=
  ⟨⟨⟨0x3fe7, 0x8000000000000000⟩, by decide +kernel⟩, .mk (1 / 2^24)⟩

private def observed (op : Witness.X87.Op) (pc rc : BitVec 2) : Option (Result X87Extended80) :=
  (ErasedWitness.x87? op pc rc one tiny).map (Result.map fun w => w.approx.raw)

example : observed .add 1 0 = none := rfl
example : observed .add 0 0 = some ⟨one.approx.raw, { inexact := true }⟩ := by decide +kernel
example : observed .add 0 2 =
    some ⟨⟨0x3fff, 0x8000010000000000⟩, { inexact := true }⟩ := by decide +kernel
example : observed .add 2 0 = some ⟨⟨0x3fff, 0x8000008000000000⟩, {}⟩ := by decide +kernel
example : observed .mul 3 3 = some ⟨tiny.approx.raw, {}⟩ := by decide +kernel
#guard observed .add 0 1 == some ⟨one.approx.raw, { inexact := true }⟩

example : Formats.Supported80.ofRaw? ⟨1, 0⟩ = none := by decide +kernel

private def payload : ErasedWitness.X87Real :=
  ⟨⟨⟨0x7fff, 0x8000000000000123⟩, by decide +kernel⟩, .mk 0⟩

example : Witness.compare? payload one = none := by decide +kernel
example : (ErasedWitness.x87? .mul 3 0 one payload).map (Result.map fun w => w.approx.raw) =
    some ⟨⟨0x7fff, 0xc000000000000123⟩, { invalidOperation := true }⟩ := by decide +kernel
