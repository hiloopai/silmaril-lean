module

import Silmaril.Machine.VectorMath.Relations.Thms

open Silmaril.Machine.VectorMath Silmaril.Numeric.Ieee754

private def sv : Sve.Shape := ⟨2, by decide, .e32⟩
private def rv : Rvv.Shape := ⟨0, .e32, .m2, by decide⟩
private def m : FP.ArmMode := ⟨.nearestTiesToEven, by decide⟩

-- YMM, two SVE quads and an RVV pair of 128-bit registers all have eight lanes.
-- Only lane zero divides 1 by zero. Inactive 0/0 must not raise invalid.
private def p : Relations.Packed .binary32 sv.lanes :=
  ⟨.ymm, .ps .ymm, rfl, .div, 0x3f800000, 0, 0x7f80000100000000, .merge 1⟩

private theorem numeric : p.NonNaN m := by unfold Relations.Packed.NonNaN; decide +kernel
private theorem tiny : p.SameUnderflow m := by unfold Relations.Packed.SameUnderflow; decide +kernel

example : Sve.fp (s := sv) .single m p.active p.off p.vector = p.observed m :=
  Relations.sve_eq (s := sv) .single p m numeric tiny

private def c : Rvv.Control rv := ⟨⟨1, by decide⟩, fun _ => true, .agnostic, .agnostic⟩

example : Rvv.fp (s := rv) .single m.val c (fun _ => false) p.off p.vector = p.observed m := by
  apply Relations.rvv_eq (s := rv) .single p m c _ _ numeric
  · apply funext; decide +kernel
  · intro i _; simp; rfl

example : (p.observed m ⟨1, by decide⟩).value.bits = 0x7f800001 := by decide +kernel
example : FP.raised (p.observed m) = Flags.singleton .divisionByZero := by decide +kernel

-- The arithmetic policy condition is necessary here. The x86 payload survives.
private def nan : Relations.Packed .binary32 4 :=
  ⟨.xmm, .ps .xmm, rfl, .add, 0x7fc00042, 0, 0, .all⟩
example : (nan.observed m 0).value.bits.toNat ≠
    (Neon.fp .single m nan.vector ⟨0, by decide⟩).value.bits.toNat :=
  by decide +kernel
