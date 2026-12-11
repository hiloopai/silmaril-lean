module

public import Silmaril.Machine.VectorMath.Arm.Thms
public import Silmaril.Machine.VectorMath.Integer.Thms
public import Silmaril.Machine.VectorMath.Horizontal.Thms
public import Silmaril.Machine.VectorMath.FP.Thms
public import Silmaril.Numeric.Vec.IEEE.Thms
public import Silmaril.Numeric.Vec.Word.Thms

/-! # Opt-in scalarization of Arm and RVV mathematical intrinsics -/

public section
namespace Silmaril.Machine.VectorMath
open Numeric Numeric.Ieee754

-- Expose the portable maps and selectors. Keep policy and overflow predicates
-- intact so the caller can use active-lane and saturation hypotheses.
attribute [devectorize] Neon.add Neon.cmeq Neon.binary Neon.mla Neon.uqadd
  Sve.select Sve.add Sve.cmpeq Sve.binary Sve.mla Sve.uqadd Sve.rev
  Rvv.write Rvv.vadd Rvv.vmseq Rvv.binary Rvv.vmacc Rvv.vsaddu Rvv.vaaddu Rvv.vrgather

@[devectorize] theorem Neon.ext_apply {e : Element} (k : Fin (Neon.lanes e))
    (x y : Neon.Data e) (i : Fin (Neon.lanes e)) :
    Neon.ext k x y i = if i.val + k.val < Neon.lanes e then x (i + k) else y (i + k) := by
  simp only [Neon.ext, Vec.shuffle_apply]; split <;> rfl

theorem Neon.mla_word {e : Element} (h : e ≠ .e64) (acc x y : Neon.Data e) :
    Neon.mla h acc x y = Vec.Word.add acc (Vec.Word.mul x y) := rfl

theorem Sve.mla_word {s : Sve.Shape} (pg : Sve.Pred s) (acc x y : Sve.Data s) :
    Sve.mla pg acc x y = Vec.select pg (Vec.Word.add acc (Vec.Word.mul x y)) acc := rfl

/-- Choosing to keep agnostic lanes realizes ordinary masked accumulation. -/
theorem Rvv.vmacc_word {s : Rvv.Shape} (c : Rvv.Control s) (acc x y : Rvv.Data s) :
    Rvv.vmacc c (fun _ => false) acc x y =
      Vec.select c.active (Vec.Word.add acc (Vec.Word.mul x y)) acc := by
  funext i; simp only [devectorize, Bool.false_eq_true, and_false, ↓reduceIte]

namespace FP.Op
variable {F : Std.Interchange} {n : Nat} (m : RoundingMode) (x y z : Values F n)

@[devectorize] theorem riscv_add : (add x y).riscv m = Vec.IEEE.add m x y := rfl
@[devectorize] theorem riscv_sub : (sub x y).riscv m = Vec.IEEE.sub m x y := rfl
@[devectorize] theorem riscv_mul : (mul x y).riscv m = Vec.IEEE.mul m x y := rfl
@[devectorize] theorem riscv_div : (div x y).riscv m = Vec.IEEE.div m x y := rfl
@[devectorize] theorem riscv_fma : (fma x y z).riscv m = Vec.IEEE.fma m x y z := rfl

@[devectorize] theorem riscv_signed (a : Integers F n) :
    (signed a).riscv m = Vec.IEEE.ofInt m (Vec.map BitVec.toInt a) := rfl

@[devectorize] theorem riscv_unsigned (a : Integers F n) :
    (unsigned a).riscv m = Vec.IEEE.ofInt m (Vec.map (fun b => (b.toNat : Int)) a) := rfl

attribute [devectorize] arm_value

/-- Arm flags retain the before-rounding tininess convention. -/
@[devectorize] theorem arm_flags (op : FP.Op F n) (rc : ArmMode) (i : Fin n) :
    (op.arm rc i).flags = (Std.deliverQ F.fmt .beforeRounding rc.val (op.outcome rc.val i)).2 :=
  rfl

end FP.Op

attribute [devectorize] Neon.fp

@[devectorize] theorem Sve.fp_masked {s : Sve.Shape} (f : FP.Format s.element) (m : FP.ArmMode)
    (pg : Sve.Pred s) (off : FP.Values f.ieee s.lanes) (op : FP.Op f.ieee s.lanes) :
    Sve.fp f m pg off op = Vec.IEEE.masked pg (op.arm m) off := rfl

@[devectorize] theorem Rvv.fp_masked {s : Rvv.Shape} (f : FP.Format s.sew) (m : RoundingMode)
    (c : Rvv.Control s) (ones : Rvv.Mask s) (old : FP.Values f.ieee s.vlmax)
    (op : FP.Op f.ieee s.vlmax) :
    Rvv.fp f m c ones old op = Vec.IEEE.masked c.active (op.riscv m)
      (fun i => if c.inactive i = .agnostic ∧ ones i then ⟨BitVec.allOnes _⟩ else old i) := rfl

end Silmaril.Machine.VectorMath
