module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallAst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeElab.Defs

@[expose] public section

/-! # `LCTree` bodies at arbitrary source locations, and the typed trees elaboration builds

These generalize `KTreesBodyElab.Defs` (`KTree`, two parameters) to `LCTree t n`, whose leaves
read any of the `n` locals `x_0, …, x_{n-1}`. Literals, operators, rotations and direct calls are
`KTree`'s, with the same cell numbering and fuel.

* `LCTree.Shaped e i`: `i` is `e.wax` (`LCallAst.Defs`) with arbitrary locations and hints, except
  that a direct call carries no `targets` hint and a literal (`kLitAt`) carries none.
* `LCTree.NoHints e i`: no node of `i` that lowering reads carries a hint.
* `LCTree.elabDepth e`: the fuel production elaboration spends below the root's own unit: one per
  operator or rotation level, two per call level, `litDepth` per literal.
* `LCTree.cellCount`, `LCTree.cell`, `LCTree.typedAt`: as for `KTree`, with a local read taking
  one fresh cell (`elabAt_get_local`).
* `LCTree.SetLocal k e j`: `j` is the hint-free write `x_k = v` with `v` shaped as `e`.
* `lcTypedSets ws js c`: the typed writes, their values' cells numbered from `c` in order;
  `lcCells ws` is how many cells they take.
* `LCFn.elabDepth f`: the largest `elabDepth` of the function's writes and value, and
  `lcDepth fs` the largest over the module. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile

variable {t : Silmaril.Wasm.IntType} {n : Nat}

/-- The dispatcher fuel the tree needs below the root's own unit. -/
def LCTree.elabDepth : LCTree t n → Nat
  | .local _ => 0
  | .lit b => litDepth t b
  | .bin _ a b => max a.elabDepth b.elabDepth + 1
  | .call _ a b => max a.elabDepth b.elabDepth + 2

/-- The number of cells elaboration makes. -/
def LCTree.cellCount : LCTree t n → Nat
  | .local _ => 1
  | .lit _ => litCells t
  | .bin _ a b => a.cellCount + b.cellCount
  | .call _ a b => a.cellCount + b.cellCount + 1

/-- The root's cell, with cells numbered from `k`. -/
def LCTree.cell : LCTree t n → Nat → Nat
  | .local _, k => k
  | .lit _, k => k + litCells t - 1
  | .bin _ a _, k => a.cell k
  | .call _ a b, k => k + a.cellCount + b.cellCount

/-- `i` is `e.wax` with arbitrary locations and hints (no `targets` hint on a call). -/
inductive LCTree.Shaped : LCTree t n → Instr Loc → Prop
  | «local» (k : Fin n) (x : Ident) (info : Loc) (hints : Hints)
      (hx : x.desc = Convert.localName k.val) :
      LCTree.Shaped (.local k) (.mk (.get x) info hints)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : LCTree t n) (op : Located BinOp) (ia ib : Instr Loc)
      (info : Loc) (hints : Hints) (hop : Convert.intBinOp o = some op.desc)
      (ha : LCTree.Shaped a ia) (hb : LCTree.Shaped b ib) :
      LCTree.Shaped (.bin o a b) (.mk (.binOp op ia ib) info hints)
  | rot (o : Silmaril.Wasm.IntBinOp) (a b : LCTree t n) (m : Ident) (finfo : Loc)
      (fhints : Hints) (ia ib : Instr Loc) (info : Loc) (hints : Hints)
      (hrot : o = .rotl ∨ o = .rotr) (hm : m.desc = if o == .rotl then "rotl" else "rotr")
      (ha : LCTree.Shaped a ia) (hb : LCTree.Shaped b ib) :
      LCTree.Shaped (.bin o a b)
        (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints)
  | lit (b : BitVec t.width) (lo lop li lc : Loc) :
      LCTree.Shaped (.lit b) (kLitAt t b lo lop li lc)
  | call (j : Nat) (a b : LCTree t n) (f : Ident) (cinfo : Loc) (chints : Hints)
      (ia ib : Instr Loc) (info : Loc) (hints : Hints) (hf : f.desc = Convert.funcName j)
      (htg : hints.targets = none) (ha : LCTree.Shaped a ia) (hb : LCTree.Shaped b ib) :
      LCTree.Shaped (.call j a b) (.mk (.call (.mk (.get f) cinfo chints) [ia, ib]) info hints)

/-- The typed tree for a shaped `i`, keeping `i`'s locations and hints, cells numbered from `k`. -/
def LCTree.typedAt : LCTree t n → Instr Loc → Nat → TypedInstr
  | .local _, .mk (.get x) info hints, k => .mk (.get x) (annot #[k] info) hints
  | .lit _, i, k => litTypedOf i k
  | .bin _ a b, .mk (.binOp op ia ib) info hints, k =>
    .mk (.binOp op (a.typedAt ia k) (b.typedAt ib (k + a.cellCount))) (annot #[a.cell k] info)
      hints
  | .bin _ a b, .mk (.call (.mk (.structGet ia m) finfo _) [ib]) _ _, k =>
    .mk (.call (.mk (.structGet (a.typedAt ia k) m) (annot #[] finfo) {})
        [b.typedAt ib (k + a.cellCount)])
      (annot #[a.cell k] finfo) {}
  | .call _ a b, .mk (.call (.mk (.get f) cinfo chints) [ia, ib]) info hints, k =>
    .mk (.call (.mk (.get f) (annot #[] cinfo) chints)
        [a.typedAt ia k, b.typedAt ib (k + a.cellCount)])
      (annot #[k + a.cellCount + b.cellCount] info) hints
  | _, _, _ => .mk .nop (annot #[] Loc.dummy) {}

/-- No node of `i` that lowering reads carries a hint. -/
def LCTree.NoHints : LCTree t n → Instr Loc → Prop
  | .local _, .mk _ _ h => Lower.Hints.isEmpty h = true
  | .bin _ a b, .mk (.binOp _ ia ib) _ h =>
    Lower.Hints.isEmpty h = true ∧ a.NoHints ia ∧ b.NoHints ib
  | .bin _ a b, .mk (.call (.mk (.structGet ia _) _ _) [ib]) _ _ => a.NoHints ia ∧ b.NoHints ib
  | .call _ a b, .mk (.call _ [ia, ib]) _ h =>
    Lower.Hints.isEmpty h = true ∧ a.NoHints ia ∧ b.NoHints ib
  | _, _ => True

/-- `j` is the hint-free write `x_k = v`, with `v` shaped as `e` and hint-free. -/
def LCTree.SetLocal (k : Nat) (e : LCTree t n) (j : Instr Loc) : Prop :=
  ∃ x v info hints, j = .mk (.set x none v) info hints ∧ x.desc = Convert.localName k ∧
    e.Shaped v ∧ Lower.Hints.isEmpty hints = true ∧ e.NoHints v

/-- The typed write for a `set` statement whose value is shaped as `e`. -/
def LCTree.typedSetAt (e : LCTree t n) : Instr Loc → Nat → TypedInstr
  | .mk (.set x op v) info hints, c => .mk (.set x op (e.typedAt v c)) (annot #[] info) hints
  | _, _ => .mk .nop (annot #[] Loc.dummy) {}

/-- The typed writes, cells numbered from `c` in statement order. -/
def lcTypedSets : List (Fin n × LCTree t n) → List (Instr Loc) → Nat → List TypedInstr
  | w :: ws, j :: js, c => w.2.typedSetAt j c :: lcTypedSets ws js (c + w.2.cellCount)
  | _, _, _ => []

/-- The number of cells the writes' values take. -/
def lcCells (ws : List (Fin n × LCTree t n)) : Nat := (ws.map (·.2.cellCount)).sum

/-- The largest elaboration depth of a function's writes and value. -/
def LCFn.elabDepth (f : LCFn) : Nat :=
  (f.ws.map (·.2.elabDepth)).foldr max f.e.elabDepth

/-- The largest elaboration depth of any function of the module. -/
def lcDepth (fs : List (String × LCFn)) : Nat :=
  (fs.map (·.2.elabDepth)).foldr max 0

end Silmaril.Wasm.Wax.Full.Decompile.Param
