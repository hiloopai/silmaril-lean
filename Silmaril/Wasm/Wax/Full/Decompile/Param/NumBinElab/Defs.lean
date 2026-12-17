module

public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs

@[expose] public section

/-! # Numeric binary operators: which are valid at a type, and what production elaboration does

For a value type `vt` among the four numeric types (`NumVT`), `NumBinOk vt op` says that the Wax
binary operator `op` is a valid operator on two `vt` operands:
* `+ - * == !=`: every numeric type;
* `/ₛ % & | ^ << >>`, the signed or unsigned divisions, and the signed or unsigned comparisons:
  the integer types;
* `/` and the unsigned-less comparisons (`< > <= >=` with no signage): the float types.

`numBinStep op T st ca cb` is the result cell and the store after production `typeBinOp` on two
cells `ca`, `cb` that both hold `.valtype T`, following `Elab.Numeric` exactly:
* `+ - *`: `checkNum` accepts equal concrete types without merging, and the result is `ca`;
* the integer-only operators and float `/`: `checkInt`/`checkFloat` merge the two cells at `T`, and
  the result is `ca`;
* `== !=`: `checkNum` accepts, then a fresh `i32` cell is the result;
* the ordered comparisons: the cells are merged at `T`, then a fresh `i32` cell is the result.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumBinElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- The four numeric value types. -/
def NumVT (vt : ValType) : Prop := vt = .i32 ∨ vt = .i64 ∨ vt = .f32 ∨ vt = .f64

/-- The integer value types. -/
def isIntTy (vt : ValType) : Bool := vt == .i32 || vt == .i64

/-- `op` is a valid binary operator on two `vt` operands. -/
def NumBinOk (vt : ValType) : BinOp → Bool
  | .add | .sub | .mul | .eq | .ne => true
  | .div (some _) | .rem _ | .and | .or | .xor | .shl | .shr _
  | .lt (some _) | .gt (some _) | .le (some _) | .ge (some _) => isIntTy vt
  | .div none | .lt none | .gt none | .le none | .ge none => !isIntTy vt

/-- The result cell and store of production `typeBinOp` on two cells holding `.valtype T`. -/
def numBinStep (op : BinOp) (T : IValType) (st : Store) (ca cb : Cell) : Cell × Store :=
  match op with
  | .add | .sub | .mul => (ca, st)
  | .eq | .ne => st.make (.valtype i32)
  | .div _ | .rem _ | .and | .or | .xor | .shl | .shr _ => (ca, st.merge ca cb (.valtype T))
  | .lt _ | .gt _ | .le _ | .ge _ => (st.merge ca cb (.valtype T)).make (.valtype i32)

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumBinElab
