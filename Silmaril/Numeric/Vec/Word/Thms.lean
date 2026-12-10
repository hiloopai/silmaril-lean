module

public import Silmaril.Numeric.Vec.Word.Defs
public import Silmaril.Numeric.Vec.Thms
import Init.Data.BitVec.Lemmas

public section

namespace Silmaril.Numeric.Vec.Word

variable {w n : Nat} (x y : Vec (BitVec w) n) (i : Fin n)

@[devectorize] theorem add_apply : add x y i = x i + y i := rfl

@[devectorize] theorem sub_apply : sub x y i = x i - y i := rfl

@[devectorize] theorem mul_apply : mul x y i = x i * y i := rfl

@[devectorize] theorem ult_apply : ult x y i = (x i).ult (y i) := rfl

@[devectorize] theorem slt_apply : slt x y i = (x i).slt (y i) := rfl

@[devectorize] theorem resizeUnsigned_apply (v : Nat) :
    resizeUnsigned v x i = (x i).setWidth v := rfl

@[devectorize] theorem resizeSigned_apply (v : Nat) :
    resizeSigned v x i = (x i).signExtend v := rfl

theorem widen_unsigned {v : Nat} (h : w ≤ v) :
    (resizeUnsigned v x i).toNat = (x i).toNat := BitVec.toNat_setWidth_of_le h

theorem widen_signed {v : Nat} (h : w ≤ v) :
    (resizeSigned v x i).toInt = (x i).toInt := BitVec.toInt_signExtend_of_le h

theorem narrow_eq {v : Nat} (h : v ≤ w) : resizeSigned v x = resizeUnsigned v x :=
  funext fun j => BitVec.signExtend_eq_setWidth_of_le (x j) h

theorem narrow_widen_unsigned {v : Nat} (h : w ≤ v) :
    resizeUnsigned w (resizeUnsigned v x) = x := by
  funext j
  simp only [devectorize, BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq]

theorem narrow_widen_signed {v : Nat} (h : w ≤ v) :
    resizeSigned w (resizeSigned v x) = x := by
  funext j
  change BitVec.ofInt w (resizeSigned v x j).toInt = x j
  rw [widen_signed x j h, BitVec.ofInt_toInt]

end Silmaril.Numeric.Vec.Word
