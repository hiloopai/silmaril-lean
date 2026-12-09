module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms

@[expose] public section

/-! # Operator-tree expressions at arbitrary source locations

`OpTree.Shaped e i`: `i` is `e.wax` with arbitrary locations (on each node, identifier and
operator) and arbitrary hints, so `i` may come from a parse. Only rotation-free operators
occur: a `binOp` node needs `Convert.intBinOp o = some op.desc`. `OpTree.typedAt e i c` is
the typed tree production elaboration builds for such an `i`, keeping `i`'s locations and
hints, with cells numbered from `c` in leaf order. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile

/-- `i` is the operator-tree expression `e.wax` with arbitrary locations and hints. -/
inductive OpTree.Shaped : OpTree → Instr Loc → Prop
  | param (k : Fin 2) (x : Ident) (info : Loc) (hints : Hints)
      (hx : x.desc = Convert.localName k.val) :
      OpTree.Shaped (.param k) (.mk (.get x) info hints)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : OpTree) (op : Located BinOp) (ia ib : Instr Loc)
      (info : Loc) (hints : Hints) (hop : Convert.intBinOp o = some op.desc)
      (ha : OpTree.Shaped a ia) (hb : OpTree.Shaped b ib) :
      OpTree.Shaped (.bin o a b) (.mk (.binOp op ia ib) info hints)

/-- The typed tree for a shaped `i`, keeping `i`'s locations and hints. -/
def OpTree.typedAt : OpTree → Instr Loc → Nat → TypedInstr
  | .param _, .mk (.get x) info hints, c => .mk (.get x) (annot #[c] info) hints
  | .bin _ a b, .mk (.binOp op ia ib) info hints, c =>
    .mk (.binOp op (a.typedAt ia c) (b.typedAt ib (c + a.leaves))) (annot #[a.cell c] info) hints
  | _, _, _ => .mk .nop (annot #[] Loc.dummy) {}

end Silmaril.Wasm.Wax.Full.Decompile.Param
