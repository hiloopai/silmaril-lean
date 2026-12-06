module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs

@[expose] public section

/-! # The canonical `run()` constant module, at every numeric type

For a Wasm numeric type `t` (`i32`, `i64`, `f32` or `f64`) and a bit pattern `b` of its width:

* `numConst t b`: the constant instruction (`i*.const b` or `f*.const b`);
* `numWaxType t`: the Wax value type of `t`;
* `numLit t b`: the decompiler's literal for it (`Convert.intLit` or `Convert.floatLit`).

`constModule (.num t) (numConst t b)` is the exported constant module, and
`constModuleAst (numWaxType t) (numLit t b)` is its expected Wax AST (`Num.Defs`).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The constant instruction of numeric type `t` with bit pattern `b`. -/
def numConst : (t : Silmaril.Wasm.NumType) → BitVec t.width → Silmaril.Wasm.Instr
  | .int it, b => .intConst it b
  | .float ft, b => .floatConst ft b

/-- The Wax value type of a Wasm numeric type. -/
def numWaxType : Silmaril.Wasm.NumType → ValType
  | .int .i32 => .i32
  | .int .i64 => .i64
  | .float .f32 => .f32
  | .float .f64 => .f64

/-- The decompiler's literal for the constant `b` of numeric type `t`. -/
def numLit : (t : Silmaril.Wasm.NumType) → BitVec t.width → Instr Loc
  | .int it, b => Convert.intLit it b
  | .float ft, b => Convert.floatLit ft b

end Silmaril.Wasm.Wax.Full.Decompile.Param
