module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs

@[expose] public section

/-! # `BTree` elaboration: shapes, typed trees and cell numbering

`BTree` (`EBlock.Defs`) is the integer-tree profile with value-typed blocks `do T { e; }` in
operand position. These definitions describe what the production elaborator builds for one.

* `BTree.Shaped t e i`: the instruction `i` has the shape of `e.wax t`, at any locations and
  hints. A leaf is a `get` of `x_k`. An infix operator is a `binOp` whose operator is `e`'s
  operator (`Convert.intBinOp`). A rotation (`Convert.intBinOp o = none`) is the method call
  `a.rotl(b)` / `a.rotr(b)`: a `.call` of a `.structGet` callee named `rotName o`. A block is
  `do T { i; }` with no label, no parameters, the one result `T = Convert.numType (.int t)`, and
  exactly one body statement.
* `BTree.typedAt e i c`: the typed tree, with fresh cells numbered from `c` in elaboration
  order. A leaf takes one cell. An operator's left operand comes first, then its right operand.
  A rotation is the numeric methods lane's node: `.call (.structGet a' m) [b']` located at the
  callee's location, with no hints (`Methods.elabMethod`); its receiver comes first.
  A block takes its result cell `c` first, then its body's cells from `c + 1`.
* `BTree.cells e`: how many cells that is. `BTree.cell e c`: the cell of `e`'s value. For an
  operator that is its left operand's cell, because the elaborator merges the right operand's
  cell into it or leaves both as they are.
* `BTree.depth e`: the dispatcher fuel `e` needs beyond one. A block costs one level, like an
  operator. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- `i` has the shape of `e.wax t`, at any locations and hints. -/
inductive BTree.Shaped (t : Silmaril.Wasm.IntType) : BTree → Instr Loc → Prop
  | «local» (k : Fin 2) (x : Ident) (info : Loc) (hints : Hints)
      (hx : x.desc = Convert.localName k.val) :
      BTree.Shaped t (.local k) (.mk (.get x) info hints)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : BTree) (op : Located BinOp) (ia ib : Instr Loc)
      (info : Loc) (hints : Hints) (hop : Convert.intBinOp o = some op.desc)
      (ha : BTree.Shaped t a ia) (hb : BTree.Shaped t b ib) :
      BTree.Shaped t (.bin o a b) (.mk (.binOp op ia ib) info hints)
  | rot (o : Silmaril.Wasm.IntBinOp) (a b : BTree) (m : Ident) (finfo : Loc) (fhints : Hints)
      (ia ib : Instr Loc) (info : Loc) (hints : Hints) (hop : Convert.intBinOp o = none)
      (hm : m.desc = rotName o) (ha : BTree.Shaped t a ia) (hb : BTree.Shaped t b ib) :
      BTree.Shaped t (.bin o a b)
        (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints)
  | blk (e : BTree) (ie : Instr Loc) (bl : Loc) (info : Loc) (hints : Hints)
      (he : BTree.Shaped t e ie) :
      BTree.Shaped t (.blk e)
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ ⟨[ie], bl⟩) info hints)

/-- The number of cells the elaborator makes for `e`: one per leaf and one per block. -/
def BTree.cells : BTree → Nat
  | .local _ => 1
  | .bin _ a b => a.cells + b.cells
  | .blk e => e.cells + 1

/-- The cell of `e`'s value, when `e`'s cells are numbered from `c`. -/
def BTree.cell : BTree → Nat → Nat
  | .local _, c => c
  | .bin _ a _, c => a.cell c
  | .blk _, c => c

/-- The nesting depth: operators and blocks each add one. -/
def BTree.depth : BTree → Nat
  | .local _ => 0
  | .bin _ a b => max a.depth b.depth + 1
  | .blk e => e.depth + 1

/-- The typed tree the elaborator builds for a shaped `i`, with cells numbered from `c`. -/
def BTree.typedAt : BTree → Instr Loc → Nat → TypedInstr
  | .local _, .mk (.get x) info hints, c => .mk (.get x) (annot #[c] info) hints
  | .bin _ a b, .mk (.binOp op ia ib) info hints, c =>
    .mk (.binOp op (a.typedAt ia c) (b.typedAt ib (c + a.cells))) (annot #[a.cell c] info) hints
  | .bin _ a b, .mk (.call (.mk (.structGet ia m) finfo _) [ib]) _ _, c =>
    .mk (.call (.mk (.structGet (a.typedAt ia c) m) (annot #[] finfo) {})
        [b.typedAt ib (c + a.cells)])
      (annot #[a.cell c] finfo) {}
  | .blk e, .mk (.block l typ ⟨[ie], bl⟩) info hints, c =>
    .mk (.block l typ ⟨[e.typedAt ie (c + 1)], bl⟩) (annot #[c] info) hints
  | _, _, _ => .mk .nop (annot #[] Loc.dummy) {}

end Silmaril.Wasm.Wax.Full.Decompile.Param
