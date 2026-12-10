module

import Silmaril.Machine.VectorMath.FP.Thms

open Silmaril.Machine.VectorMath Silmaril.Numeric.Ieee754

private def nearest : FP.ArmMode := ⟨.nearestTiesToEven, by decide⟩
private def rv : Rvv.Shape := ⟨0, .e32, .m1, by decide⟩
private def c : Rvv.Control rv :=
  ⟨⟨2, by decide⟩, fun i => i.val != 1, .undisturbed, .agnostic⟩
private def raw (bits : BitVec 32) : FP.Values .binary32 4 := fun _ => ⟨bits⟩

-- An inexact product just below the smallest positive normal rounds up to it.
private def tiny : FP.Op .binary32 4 := .mul (raw 0x00800001) (raw 0x3f7ffffe)
private def armTiny := Neon.fp .single nearest tiny ⟨0, by decide⟩
private def rvTiny := Rvv.fp (s := rv) .single nearest.val c (fun _ => false)
  (raw 0) tiny ⟨0, by decide⟩

example : armTiny.value.bits = 0x00800000 ∧ armTiny.flags.underflow = true := by decide +kernel
example : rvTiny.value.bits = 0x00800000 ∧ rvTiny.flags.underflow = false := by decide +kernel

-- Inactive signaling NaN bits are preserved without signaling. Tail fill raises no flags.
private def mixed := Rvv.fp (s := rv) .single .towardZero c (fun _ => true)
  (raw 0x7f800001) (.div (fun i => if i.val = 0 then ⟨0x3f800000⟩ else ⟨0⟩) (raw 0))

example : (mixed ⟨1, by decide⟩).value.bits = 0x7f800001 := by decide +kernel
example : (mixed ⟨2, by decide⟩).value.bits = 0xffffffff := by decide +kernel
example : FP.raised mixed = Flags.singleton .divisionByZero := by decide +kernel

private def sv : Sve.Shape := ⟨3, by decide, .e64⟩
private def converted := Sve.fp (s := sv) .double ⟨.towardPositive, by decide⟩
  (fun i => i.val == 5) (fun _ => ⟨0⟩) (.unsigned (fun _ => 9007199254740993))

example : (converted ⟨5, by decide⟩).value.bits = 0x4340000000000001 := by decide +kernel
example : (converted ⟨0, by decide⟩).flags = Flags.empty := by decide +kernel

-- Infinity times zero signals even with a quiet NaN addend.
private def special := Neon.fp .single nearest (.fma (raw 0x7f800000) (raw 0) (raw 0x7fc00042))
example : (special ⟨0, by decide⟩).value.bits = 0x7fc00000 := by decide +kernel
example : FP.raised special = Flags.singleton .invalidOperation := by decide +kernel

-- The active product of negative zero and one preserves the sign bit.
-- Signaling NaN inputs in the masked body and tail raise no invalid flag.
private def guarded (cfg : Rvv.Control rv) :=
  Rvv.fp (s := rv) .single nearest.val cfg (fun _ => true) (raw 0x7fc00042)
    (.mul (fun i => if i.val = 0 then ⟨0x80000000⟩ else ⟨0x7f800001⟩) (raw 0x3f800000))

example : (guarded c ⟨0, by decide⟩).value.bits = 0x80000000 := by decide +kernel
example : (guarded c ⟨1, by decide⟩).value.bits = 0x7fc00042 := by decide +kernel
example : FP.raised (guarded c) = Flags.empty := by decide +kernel
example : (guarded { c with vl := 0 } ⟨3, by decide⟩).value.bits = 0x7fc00042 :=
  by decide +kernel
