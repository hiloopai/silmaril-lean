module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees.Defs

@[expose] public section

/-! # `BTree` as an `XTree`, and its encoder size bound

`BTree.toX t` embeds a tree in `XTree` (`XTrees.Defs`):
* a parameter is `local k`;
* an operator is `bin t o`;
* a block is `block (.int t)`.

`btFn t e` is the one-function `XFnL` with signature `(t, t) → t`, no declared locals, no writes
and body `e.toX t`. `BTree.encBound` is the per-node byte bound of the production encoder, as
`XTreeEncode.xBound` gives it on the embedding:
* 6 per parameter (`local.get` and its LEB128 index);
* 1 per operator;
* 3 per block (`block`, its one-byte block type, `end`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The `XTree` of a tree at integer type `t`. -/
def BTree.toX (t : Silmaril.Wasm.IntType) : BTree → XTree
  | .local k => .local k.val
  | .bin o a b => .bin t o (a.toX t) (b.toX t)
  | .blk e => .block (.int t) (e.toX t)

/-- The one-function `XFnL` of `bMod t e`. -/
def btFn (t : Silmaril.Wasm.IntType) (e : BTree) : XFnL :=
  ⟨([.int t, .int t], .int t), [], [], e.toX t⟩

/-- The production encoder's byte bound on a tree's code. -/
def BTree.encBound : BTree → Nat
  | .local _ => 6
  | .bin _ a b => a.encBound + b.encBound + 1
  | .blk e => e.encBound + 3

end Silmaril.Wasm.Wax.Full.Decompile.Param
