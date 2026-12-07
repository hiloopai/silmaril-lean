module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Defs

@[expose] public section

/-! # The WAT text of the block subprofile's lowered target

`btLowered t e` (`BTreeResolve`) is the single-function module whose body `btTcode t e` has one
unlabelled value `block` per Wax block. These are the two measures its WAT read-back uses:

* `BTree.blockDepth e`: how deeply blocks nest. Wax's native printer indents a block's body one
  level further in, so the body's deepest lines are at depth `1 + e.blockDepth`. Operators add no
  indentation, so this is not `BTree.depth`.
* `btToks t e`: the WAT tokens of the body, in identifier form. A leaf is `local.get $x_k`, an
  operator its keyword after its operands, and a block `block (result T) … end`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Formats.SExpEncoding

/-- How deeply blocks nest. -/
def BTree.blockDepth : BTree → Nat
  | .local _ => 0
  | .bin _ a b => max a.blockDepth b.blockDepth
  | .blk e => e.blockDepth + 1

/-- The WAT tokens of a tree's body, in identifier form. -/
def btToks (t : Silmaril.Wasm.IntType) : BTree → List SExp
  | .local k => [.atom (.sym "local.get"), .atom (.id (Convert.localName k.val))]
  | .bin o a b => btToks t a ++ btToks t b ++ [.atom (.sym (opKeyword t o))]
  | .blk e => .atom (.sym "block") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
      (btToks t e ++ [.atom (.sym "end")])

end Silmaril.Wasm.Wax.Full.Decompile.Param
