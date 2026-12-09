module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Defs

@[expose] public section

/-! # Elaborating `LTree` operands: shapes, typed trees and the locals' typing

These definitions belong to the declared-local lowering lane. They are stated against the stable
`LTree` interface (`LTree.wax` and friends, #9369) and mirror their `OpTree` counterparts
(`OpTree.Shaped`, `typedAt`, `cell`, `leaves`, `depth`, `NoRot`, `LocalsTyped`). Leaves are any of
the `n` locals instead of the two parameters.

* `LTree.Shaped e i`: `i` is `e.wax` up to locations and hints. A leaf is `get x` for an
  identifier `x` named `x_k`.
* `LTree.typedAt e i c`: the typed tree the elaborator builds, with cells numbered from `c` in leaf
  order. It keeps `i`'s locations and hints.
* `LTree.TypedInt`, `LTree.NoHints`: the typing and hint facts the lowering induction consumes,
  as `OpTree.TypedInt`/`NoHints`.
* `LocalsTypedN s t n`: every local `x_k`, `k < n`, is bound in `s` to a cell holding `t` that is
  not in `uninit`. This is the initialization premise of a read (`DLocalInit`, #9338) for every
  leaf at once. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- The operator nesting depth. -/
def LTree.depth {n : Nat} : LTree n → Nat
  | .local _ => 0
  | .bin _ a b => max a.depth b.depth + 1

/-- The number of leaves, which is the number of cells the elaborator makes. -/
def LTree.leaves {n : Nat} : LTree n → Nat
  | .local _ => 1
  | .bin _ a b => a.leaves + b.leaves

/-- The first leaf's cell, when the cells are numbered from `c` in leaf order. -/
def LTree.cell {n : Nat} : LTree n → Nat → Nat
  | .local _, c => c
  | .bin _ a _, c => a.cell c

/-- Rotation-free trees: every operator is an infix `binOp`. -/
def LTree.NoRot {n : Nat} : LTree n → Prop
  | .local _ => True
  | .bin o a b => o ≠ .rotl ∧ o ≠ .rotr ∧ LTree.NoRot a ∧ LTree.NoRot b

/-- `i` is `e.wax` up to locations and hints. -/
inductive LTree.Shaped {n : Nat} : LTree n → Instr Loc → Prop
  | local (k : Fin n) (x : Ident) (info : Loc) (hints : Hints)
      (hx : x.desc = Convert.localName k.val) :
      LTree.Shaped (.local k) (.mk (.get x) info hints)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : LTree n) (op : Located BinOp) (ia ib : Instr Loc)
      (info : Loc) (hints : Hints) (hop : Convert.intBinOp o = some op.desc)
      (ha : LTree.Shaped a ia) (hb : LTree.Shaped b ib) :
      LTree.Shaped (.bin o a b) (.mk (.binOp op ia ib) info hints)

/-- The typed tree for a shaped `i`, keeping `i`'s locations and hints. -/
def LTree.typedAt {n : Nat} : LTree n → Instr Loc → Nat → TypedInstr
  | .local _, .mk (.get x) info hints, c => .mk (.get x) (annot #[c] info) hints
  | .bin _ a b, .mk (.binOp op ia ib) info hints, c =>
    .mk (.binOp op (a.typedAt ia c) (b.typedAt ib (c + a.leaves))) (annot #[a.cell c] info) hints
  | _, _, _ => .mk .nop (annot #[] Loc.dummy) {}

/-- Every local `x_k`, `k < n`, is bound to an initialized cell holding `t`. -/
def LocalsTypedN (s : State) (t : IValType) (n : Nat) : Prop :=
  ∀ k : Fin n, ∃ l, s.locals.lookup (Convert.localName k.val) = some l ∧
    s.store.get l.cell = .valtype t ∧ l.cell ∉ s.uninit

/-- Every `binOp` left operand of `e.typedAt i c` has type `ival t` under `T`. -/
def LTree.TypedInt {n : Nat} (T : Typing) (t : Silmaril.Wasm.IntType) :
    LTree n → Instr Loc → Nat → Prop
  | .bin _ a b, .mk (.binOp _ ia ib) _ _, c =>
    T.valType? (a.typedAt ia c) = some (ival t) ∧
      a.TypedInt T t ia c ∧ b.TypedInt T t ib (c + a.leaves)
  | _, _, _ => True

/-- Every node of `i` carries empty hints. -/
def LTree.NoHints {n : Nat} : LTree n → Instr Loc → Prop
  | .local _, .mk _ _ h => Lower.Hints.isEmpty h = true
  | .bin _ a b, .mk (.binOp _ ia ib) _ h =>
    Lower.Hints.isEmpty h = true ∧ a.NoHints ia ∧ b.NoHints ib
  | _, _ => True

end Silmaril.Wasm.Wax.Full.Decompile.Param
