module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs

@[expose] public section

/-! # The decompiled Wax expression of an `STree`

Definitions only, with no elaboration, lowering or source proofs, so any lane can import it.

* `STree.wax e`: the Wax expression. Leaves, operators (rotations as method calls, `binBody`) and
  blocks are `BTree.wax`'s at `.i32` (`STree.wax_toS`). An `if` is `iWax`'s node
  `if c => i32 { a } else { b }`, with no label, no parameters and the one result `i32`
  (`STree.iWax_toS`).
* `BTree.toS`: the embedding of the EBlock `BTree` (no `if`) into `STree`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The decompiled Wax expression of an `STree`. -/
def STree.wax : STree → Instr Loc
  | .local k => Convert.mk (.get (Convert.ident (Convert.localName k.val)))
  | .bin o a b => binBody o a.wax b.wax
  | .blk e => Convert.mk (.block none ⟨[], [Convert.numType (.int .i32)]⟩ (Convert.L [e.wax]))
  | .ite c a b => Convert.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ c.wax
      (Convert.L [a.wax]) (some (Convert.L [b.wax])))

/-- The `STree` of an EBlock `BTree` (no `if`). -/
def BTree.toS : BTree → STree
  | .local k => .local k
  | .bin o a b => .bin o a.toS b.toS
  | .blk e => .blk e.toS

end Silmaril.Wasm.Wax.Full.Decompile.Param
