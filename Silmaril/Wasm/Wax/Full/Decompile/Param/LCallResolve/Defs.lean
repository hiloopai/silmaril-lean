module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCall.Defs

/-! # Production resolution of the `LCall` family's bodies: definitions

The explicit resolved (binary-spelling) body of an `LCFn`, shared by the read-back, resolution
and validation results for the family.

* `lcConst t b`: the resolved integer constant.
* `LCTree.bcode`: a tree's resolved code, in post-order. Locals and calls are resolved to their
  indices: `local.get k`, `call j`.
* `lcBcode f`: each write's resolved code and `local.set k`, then the value's resolved code.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The resolved integer constant of width `t`. -/
def lcConst : (t : Silmaril.Wasm.IntType) → BitVec t.width → Target.BConst
  | .i32, b => .i32 b.toNat.toUInt32
  | .i64, b => .i64 b.toNat.toUInt64

/-- A tree's resolved code, in post-order. -/
def LCTree.bcode {t : Silmaril.Wasm.IntType} {n : Nat} : LCTree t n → List Target.BInstr
  | .local k => [.localGet k.val]
  | .lit b => [.const (lcConst t b)]
  | .bin o a b => a.bcode ++ b.bcode ++ [.binOp (tnum t o)]
  | .call j a b => a.bcode ++ b.bcode ++ [.call j]

/-- A function's resolved body: each write's code and `local.set`, then the value's code. -/
def lcBcode (f : LCFn) : List Target.BInstr :=
  f.ws.flatMap (fun w => w.2.bcode ++ [.localSet w.1.val]) ++ f.e.bcode

end Silmaril.Wasm.Wax.Full.Decompile.Param
