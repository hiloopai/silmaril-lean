module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Defs

@[expose] public section

/-! # The lowered target of the block subprofile

`btLowered t e` is the explicit lowered text module (`Target.Text.Module`) for `bMod t e`
(`EBlock.Defs`). It has the shape of the operator-tree target `treeLowered`: the type `t_0`, and
the function `f_0` with parameters `x_0`, `x_1`, **no declared locals**, exported as `run`. Its body
is `btTcode t e`, the post-order text code of the tree:
* a leaf is `local.get $x_k`;
* an operator is its operands' code, then the operator;
* a block `do T { b; }` is **one unlabelled `block` with the value block type `T`**, whose body is
  `b`'s code. It is not flattened into the surrounding code.

`Task.lowerBT t e` is the **lowering premise**. It says that production `Lower.lowerModule`
lowers every module equal, up to locations, to the decompiled AST `bAst t e` to exactly
`btLowered t e`. It is stated here, not proved. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The post-order text code of a tree at integer type `t`. A block is one unlabelled `block`
with result type `t`. -/
def btTcode (t : Silmaril.Wasm.IntType) : BTree → List Target.TInstr
  | .local k => [.localGet (.id (Convert.localName k.val))]
  | .bin o a b => btTcode t a ++ btTcode t b ++ [.binOp (tnum t o)]
  | .blk e => [.block none (some (.valType (tval t))) (btTcode t e)]

/-- The explicit lowered module: the operator-tree target's type and function, with no
declared locals and body `btTcode t e`. -/
def btLowered (t : Silmaril.Wasm.IntType) (e : BTree) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[(none, tval t), (none, tval t)], results := #[tval t] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .func (some "f_0")
          (some (.id "t_0"), some { params := #[(some (Convert.localName 0), tval t),
            (some (Convert.localName 1), tval t)], results := #[tval t] })
          []
          (btTcode t e)
          ["run"]
          none ] }

/-- **The lowering premise** of the block subprofile (not proved here). -/
def Task.lowerBT (t : Silmaril.Wasm.IntType) (e : BTree) : Prop :=
  ∀ p, SameUpToLoc p (bAst t e) → Lower.lowerModule p = .ok (btLowered t e)

end Silmaril.Wasm.Wax.Full.Decompile.Param
