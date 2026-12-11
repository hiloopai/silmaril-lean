module

import Silmaril.Machine.VectorMath.Enclosure.Thms

open Silmaril.Machine.VectorMath Silmaril.Numeric.Ieee754 Silmaril.Numeric.Approx

-- A scalar certificate applies to a merging SVE lane even when Arm
-- observes a different underflow flag.
example {s : Sve.Shape} (f : FP.Format s.element) (m : FP.ArmMode) (pg : Sve.Pred s)
    (x y z : FP.Values f.ieee s.lanes) (i : Fin s.lanes) (h : pg i = true)
    {a b c : Ball ℚ ℚ} {dst : Ball (Binary f.ieee) Binary32}
    (ok : ((a.mulRat b).addRat c).withBinaryRadius? .binary32
      (Binary.fmaWith m.val (x i) (y i) (z i)).value = some dst)
    {u v w : ℝ} (hu : Value.finite u ∈ enclose a) (hv : Value.finite v ∈ enclose b)
    (hw : Value.finite w ∈ enclose c) :
    dst.center = (Sve.fp f m pg z (.fma x y z) i).value ∧
      Value.finite (u * v + w) ∈ enclose dst := by
  refine FP.fma_enclosure _ i m.val (x i) (y i) (z i) ?_ ok hu hv hw
  simp only [devectorize, h, ↓reduceIte]

-- One exact unit plus half a binary32 ulp. The tie rounds down to
-- one, so the smallest binary16 subnormal covers the displacement.
private def m : FP.ArmMode := ⟨.nearestTiesToEven, by decide⟩
private def ones : FP.Values .binary32 4 := fun _ => ⟨0x3f800000⟩
private def tiny : FP.Values .binary32 4 := fun _ => ⟨0x33800000⟩
private def out := Neon.fp .single m (.fma ones ones tiny) ⟨0, by decide⟩
private def one : Ball ℚ ℚ := ⟨1, 0⟩
private def exactSum := (one.mulRat one).addRat ⟨1 / 2^24, 0⟩

example : (exactSum.withBinaryRadius? .binary16 out.value).map (fun b => b.radius.bits.toNat) =
    some 1 := by decide +kernel
example : (exactSum.withBinaryRadius? .binary16 (⟨0x7f800000⟩ : Binary32)).isNone :=
  by decide +kernel
