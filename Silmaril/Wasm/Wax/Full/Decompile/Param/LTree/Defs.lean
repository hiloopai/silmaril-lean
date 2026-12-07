module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs

@[expose] public section

/-! # Operator trees over any local: the declared-local operand interface

`LTree n` is `OpTree` with its leaves generalized from the two parameters (`Fin 2`) to any of `n`
locals (`Fin n`). For a function with two parameters and `nl` declared locals, take
`n = 2 + nl`, so a leaf `x_k` is a parameter (`k < 2`) or a declared local.

These definitions are the stable interface shared by the decompiler lane (source prefix) and the
declared-local lowering lane (elaboration, lowering, resolution). Each mirrors its `OpTree`
counterpart exactly:
* `LTree.wax`: the decompiler's Wax expression, where a leaf `x_k` is `get x_k`;
* `LTree.code t`: the Core code, post-order, with `local.get ⟨Convert.idx k⟩` at a leaf;
* `LTree.tcode t`: the lowered text code, post-order, with `local.get $x_k` at a leaf;
* `LTree.toX t`: the embedding into `XTree`, where a leaf is `.local k`;
* `OpTree.toL`: the embedding of a parameter-only tree.

Nothing here is a theorem about production. Rotations are representable, as in `OpTree`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- An integer operator tree whose leaves are any of `n` locals. -/
inductive LTree (n : Nat) where
  | local (k : Fin n)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : LTree n)

/-- The Wax expression of a tree, as the decompiler writes it. -/
def LTree.wax {n : Nat} : LTree n → Instr Loc
  | .local k => Convert.mk (.get (Convert.ident (Convert.localName k.val)))
  | .bin o a b => binBody o a.wax b.wax

/-- The post-order Core code at integer type `t`. -/
def LTree.code {n : Nat} (t : Silmaril.Wasm.IntType) : LTree n → List Silmaril.Wasm.Instr
  | .local k => [.localGet ⟨Convert.idx k.val⟩]
  | .bin o a b => a.code t ++ b.code t ++ [.intBinOp t o]

/-- The post-order lowered text code at integer type `t`. -/
def LTree.tcode {n : Nat} (t : Silmaril.Wasm.IntType) : LTree n → List Target.TInstr
  | .local k => [.localGet (.id (Convert.localName k.val))]
  | .bin o a b => a.tcode t ++ b.tcode t ++ [.binOp (tnum t o)]

/-- The tree as an `XTree` at type `t`. -/
def LTree.toX {n : Nat} (t : Silmaril.Wasm.IntType) : LTree n → XTree
  | .local k => .local k.val
  | .bin o a b => .bin t o (a.toX t) (b.toX t)

/-- A parameter-only tree as a tree over `2 + nl` locals. -/
def OpTree.toL (nl : Nat) : OpTree → LTree (2 + nl)
  | .param k => .local (Fin.castLE (by omega) k)
  | .bin o a b => .bin o (a.toL nl) (b.toL nl)

end Silmaril.Wasm.Wax.Full.Decompile.Param
