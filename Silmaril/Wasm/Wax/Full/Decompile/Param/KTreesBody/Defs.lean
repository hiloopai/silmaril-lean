module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Defs

/-! # The explicit resolved body of a `KTree`: definitions

* `kIntConst t b`: the resolved integer constant of width `t`.
* `KTree.bcode`: a tree's resolved (binary-spelling) code, in post-order. Parameters and calls are
  resolved to their indices: `local.get k`, `call j`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The resolved integer constant of width `t`. -/
def kIntConst : (t : Silmaril.Wasm.IntType) → BitVec t.width → Target.BConst
  | .i32, b => .i32 b.toNat.toUInt32
  | .i64, b => .i64 b.toNat.toUInt64

/-- A tree's resolved code, in post-order. -/
def KTree.bcode {t : Silmaril.Wasm.IntType} : KTree t → List Target.BInstr
  | .param k => [.localGet k.val]
  | .lit b => [.const (kIntConst t b)]
  | .bin o a b => a.bcode ++ b.bcode ++ [.binOp (tnum t o)]
  | .call j a b => a.bcode ++ b.bcode ++ [.call j]

end Silmaril.Wasm.Wax.Full.Decompile.Param
