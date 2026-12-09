module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Defs

@[expose] public section

/-! # The production writer on structured `i32` bodies (nested blocks and `if`s)

This topic covers production **`Binary.outputBytes`**, the writer that `Pipeline.compile` runs. It
does not cover the certified encoder `Binaryen.Exe.encodeModule?`. It is on the shared `STree`
model with nested value blocks and value `if`s; `STree` and `stCode` are imported, not copied.

* `stBcode e`: the binary-spelling body of the one-function output. A parameter is `local.get k`;
  an operator is its operands' code, then `binOp`; a block is an unlabelled `block` of value type
  `i32`; an `if` is the condition's code, then an unlabelled `if` of value type `i32` with both
  branches. It is the binary spelling of `stTcode e`; that resolve produces it is not claimed here.
* `stOut e = oneFuncOut (stBcode e)`: the one-function output around it (`OneFuncWriter`).
* `stBytes e`: the bytes the expression writer emits for `stBcode e`, and `stBodyBytes e` is
  them followed by the expression's `end`. `stLen e` is the length of `stBytes e`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The binary-spelling body. -/
def stBcode : STree → List Target.BInstr
  | .local k => [.localGet k.val]
  | .bin o a b => stBcode a ++ stBcode b ++ [.binOp (tnum .i32 o)]
  | .blk e => [.block () (some (.valType .i32)) (stBcode e)]
  | .ite c a b => stBcode c ++ [.if () (some (.valType .i32)) (stBcode a) (stBcode b)]

/-- The one-function output around `stBcode e`. -/
def stOut (e : STree) : Target.Output := OneFuncWriter.oneFuncOut (stBcode e)

/-- The bytes the expression writer emits for `stBcode e`. -/
def stBytes : STree → List UInt8
  | .local k => [0x20, k.val.toUInt8]
  | .bin o a b => stBytes a ++ stBytes b ++ [(Binary.binOpCode (tnum .i32 o)).toUInt8]
  | .blk e => [0x02, 0x7F] ++ stBytes e ++ [0x0B]
  | .ite c a b => stBytes c ++ [0x04, 0x7F] ++ stBytes a ++ [0x05] ++ stBytes b ++ [0x0B]

/-- The body's expression bytes: `stBytes e`, then `end`. -/
def stBodyBytes (e : STree) : List UInt8 := stBytes e ++ [0x0B]

/-- The length of `stBytes e`. -/
def stLen : STree → Nat
  | .local _ => 2
  | .bin _ a b => stLen a + stLen b + 1
  | .blk e => stLen e + 3
  | .ite c a b => stLen c + stLen a + stLen b + 4

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter
