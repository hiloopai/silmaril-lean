module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Defs
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Thms

/-! # Splitting and replacing a segment of the Forth stack -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Proofs

theorem cells_apply (base : Cell) (im : Image) (ys : List Cell)
    (bound : base.toNat + ys.length ≤ 2 ^ 32) :
    cells base (Write.apply base im ys) ys.length = ys := by
  apply List.ext_getElem (by simp [cells])
  intro i _ hi
  simp only [cells, List.getElem_reverse, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range]
  rw [Write.apply_slot _ _ _ _ bound (by omega)]
  simp only [show ys.length - 1 - (ys.length - 1 - i) = i by omega]

private theorem split (base : Cell) (im : Image) (n : Nat) :
    cells 0 im (base.toNat + n) = cells base im n ++ cells 0 im base.toNat := by
  simp [cells, List.range_add, Function.comp_def, BitVec.ofNat_add]

private theorem base_nat {depth : Cell} {inputs : Nat} (h : inputs ≤ depth.toNat) :
    (depth - BitVec.ofNat 32 inputs).toNat = depth.toNat - inputs := by
  have eq : (BitVec.ofNat 32 inputs).toNat = inputs :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h depth.isLt)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rwa [eq])), eq]

private theorem split_inputs (depth : Cell) (im : Image) {inputs : Nat} (h : inputs ≤ depth.toNat) :
    cells 0 im depth.toNat =
      cells (depth - BitVec.ofNat 32 inputs) im inputs ++ cells 0 im (depth.toNat - inputs) := by
  simpa only [base_nat h, Nat.sub_add_cancel h] using split (depth - BitVec.ofNat 32 inputs) im inputs

theorem cells_take (depth : Cell) (im : Image) {inputs : Nat} (h : inputs ≤ depth.toNat) :
    cells (depth - BitVec.ofNat 32 inputs) im inputs = (cells 0 im depth.toNat).take inputs := by
  rw [split_inputs depth im h]
  simp [cells]

private theorem below (base : Cell) (im : Image) (ys : List Cell)
    (bound : base.toNat + ys.length ≤ 2 ^ 32) :
    cells 0 (Write.apply base im ys) base.toNat = cells 0 im base.toNat := by
  unfold cells
  apply congrArg List.reverse
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  apply Write.apply_outside _ _ _ _ bound
  left
  simpa [Nat.mod_eq_of_lt (Nat.lt_trans hi' base.isLt)] using hi'

theorem cells_replace (depth : Cell) (im : Image) (ys : List Cell) {inputs : Nat}
    (h : inputs ≤ depth.toNat) (bound : depth.toNat - inputs + ys.length ≤ 2 ^ 32) :
    cells 0 (Write.apply (depth - BitVec.ofNat 32 inputs) im ys) (depth.toNat - inputs + ys.length)
      = ys ++ (cells 0 im depth.toNat).drop inputs := by
  rw [← base_nat h] at bound ⊢
  rw [split, cells_apply _ _ _ bound, below _ _ _ bound, split_inputs depth im h, base_nat h]
  simp [cells]

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Proofs
