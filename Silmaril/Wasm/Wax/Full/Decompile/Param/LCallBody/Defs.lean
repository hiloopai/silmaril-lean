module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Defs

@[expose] public section

/-! # The typed `LCTree` body that lowers to the tree's code

`LCTree.LowTyped T t e ti` is `KTree.LowTyped` (`KTreesLowerBody.Defs`) over `LCTree t n`: the
typed instruction `ti` has the shape production lowering turns into exactly `e.tcode` under the
typing `T`. A local read `x_k`, `k < n`, is a `.get x` with `x.desc = x_k` and empty hints;
literals, infix operators, rotations and direct calls are `KTree`'s cases.

`LCTree.depth` is the operator and call nesting depth; leaves have depth `0`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The operator and call nesting depth of a tree. -/
def LCTree.depth {t : Silmaril.Wasm.IntType} {n : Nat} : LCTree t n → Nat
  | .local _ => 0
  | .lit _ => 0
  | .bin _ a b => max a.depth b.depth + 1
  | .call _ a b => max a.depth b.depth + 1

/-- `ti` is a typed body of `e` in the shape production lowering turns into `e.tcode`. -/
inductive LCTree.LowTyped (T : Typing) {n : Nat} :
    (t : Silmaril.Wasm.IntType) → LCTree t n → TypedInstr → Prop
  | «local» {t : Silmaril.Wasm.IntType} (k : Fin n) (x : Ident) (a : Annot) (h : Hints)
      (hx : x.desc = Convert.localName k.val) (hh : Lower.Hints.isEmpty h = true) :
      LCTree.LowTyped T t (.local k) (.mk (.get x) a h)
  | lit32 (b : BitVec 32) (op : Located UnOp) (a ai : Annot) (h hi : Hints)
      (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
      (hT : T.valType? (typedIntLeaf b a ai h hi) = some .i32) :
      LCTree.LowTyped T .i32 (.lit b) (typedIntLit b op a ai h hi)
  | lit64 (b : BitVec 64) (op : Located UnOp) (a ai ac : Annot) (h hi hc : Hints)
      (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
      (hhc : Lower.Hints.isEmpty hc = true)
      (hT : T.valType? (typedI64Leaf b a ai h hi) = some .i64) :
      LCTree.LowTyped T .i64 (.lit b) (typedI64Lit b op a ai ac h hi hc)
  | bin {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntBinOp) (a b : LCTree t n)
      (op : Located BinOp) (ta tb : TypedInstr) (an : Annot) (h : Hints)
      (hop : Convert.intBinOp o = some op.desc) (hh : Lower.Hints.isEmpty h = true)
      (hT : T.valType? ta = some (ival t))
      (ha : LCTree.LowTyped T t a ta) (hb : LCTree.LowTyped T t b tb) :
      LCTree.LowTyped T t (.bin o a b) (.mk (.binOp op ta tb) an h)
  | rot {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntBinOp) (a b : LCTree t n) (m : Ident)
      (ta tb : TypedInstr) (am an : Annot) (hm h : Hints)
      (hop : Convert.intBinOp o = none) (hmn : m.desc = rotName o)
      (hh : Lower.Hints.isEmpty h = true) (hT : T.valType? ta = some (ival t))
      (ha : LCTree.LowTyped T t a ta) (hb : LCTree.LowTyped T t b tb) :
      LCTree.LowTyped T t (.bin o a b) (.mk (.call (.mk (.structGet ta m) am hm) [tb]) an h)
  | call {t : Silmaril.Wasm.IntType} (j : Nat) (a b : LCTree t n) (l : Loc) (am an : Annot)
      (hm h : Hints) (ta tb : TypedInstr) (hc : am.cells.isEmpty = true)
      (hh : Lower.Hints.isEmpty h = true)
      (ha : LCTree.LowTyped T t a ta) (hb : LCTree.LowTyped T t b tb) :
      LCTree.LowTyped T t (.call j a b)
        (.mk (.call (.mk (.get ⟨Convert.funcName j, l⟩) am hm) [ta, tb]) an h)

end Silmaril.Wasm.Wax.Full.Decompile.Param
