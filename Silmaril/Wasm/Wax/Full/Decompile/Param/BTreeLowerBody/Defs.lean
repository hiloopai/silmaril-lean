module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Defs

/-! # The typed body that lowers to a `BTree`'s code

`BTree.LowTyped T t e ti` says the typed instruction `ti` has the shape production lowering needs
to emit exactly `btTcode t e` (`BTreeResolve.Defs`), under the typing `T`. It is the lowering
side's contract with body elaboration (`Param/BTreeElab`, another lane): whatever elaboration
produces, it suffices to show it is `LowTyped`. Node by node:
* **parameter** `x_k`: a `.get x` with `x.desc = x_k`, empty hints. This is `KTree.LowTyped.param`;
* **infix operator** (non-rotation): `.binOp op a b` with `Convert.intBinOp o = some op.desc`,
  the left operand typed `ival t`, empty hints. This is `KTree.LowTyped.bin`;
* **rotation** (`Convert.intBinOp o = none`): the method call `a.rotl(b)` / `a.rotr(b)`, a
  `.call` of a `.structGet a m` callee with `m.desc = rotName o`, the receiver typed `ival t`,
  empty outer hints. This is `KTree.LowTyped.rot`;
* **block** `do T { b; }`: `.block none ⟨[], [T]⟩ ⟨[j], l⟩` with no label, the declared result
  `[Convert.numType (.int t)]`, one body instruction `j` that is `LowTyped` for `b`, and empty
  hints. This is the typed shape of `BlockElab.elabAt_block` (#9445).

Locations and annotations are arbitrary, apart from the left operand's or receiver's type that the
operator reads. The fuel bound uses the
elaboration lane's `BTree.depth` (`BTreeElab.Defs`), so one depth serves both halves. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The typed shape** production lowering turns into `btTcode t e`. -/
inductive BTree.LowTyped (T : Typing) (t : Silmaril.Wasm.IntType) : BTree → TypedInstr → Prop
  | param (k : Fin 2) (x : Ident) (a : Annot) (h : Hints)
      (hx : x.desc = Convert.localName k.val) (hh : Lower.Hints.isEmpty h = true) :
      BTree.LowTyped T t (.local k) (.mk (.get x) a h)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : BTree) (op : Located BinOp) (ta tb : TypedInstr)
      (an : Annot) (h : Hints) (hop : Convert.intBinOp o = some op.desc)
      (hh : Lower.Hints.isEmpty h = true) (hT : T.valType? ta = some (ival t))
      (ha : BTree.LowTyped T t a ta) (hb : BTree.LowTyped T t b tb) :
      BTree.LowTyped T t (.bin o a b) (.mk (.binOp op ta tb) an h)
  | rot (o : Silmaril.Wasm.IntBinOp) (a b : BTree) (m : Ident) (ta tb : TypedInstr) (am an : Annot)
      (hm h : Hints) (hop : Convert.intBinOp o = none) (hmn : m.desc = rotName o)
      (hh : Lower.Hints.isEmpty h = true) (hT : T.valType? ta = some (ival t))
      (ha : BTree.LowTyped T t a ta) (hb : BTree.LowTyped T t b tb) :
      BTree.LowTyped T t (.bin o a b) (.mk (.call (.mk (.structGet ta m) am hm) [tb]) an h)
  | blk (e : BTree) (j : TypedInstr) (l : Loc) (a : Annot) (h : Hints)
      (hh : Lower.Hints.isEmpty h = true) (hj : BTree.LowTyped T t e j) :
      BTree.LowTyped T t (.blk e)
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ ⟨[j], l⟩) a h)

end Silmaril.Wasm.Wax.Full.Decompile.Param
