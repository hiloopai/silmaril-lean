module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowerBody.Defs

@[expose] public section

/-! # The typed `STree` body that lowers to `stTcode`

`STree.LowTyped T e ti` says the typed instruction `ti` has the shape production lowering needs to
emit exactly `stTcode e` (`Param/STree/Defs`) under the typing `T`. Everything is `i32`. It is the
lowering side's contract with body elaboration: whatever elaboration produces, it suffices to show
it is `LowTyped`. Node by node, it extends `BTree.LowTyped` at `i32`:
* **parameter** `x_k`: `.get x` with `x.desc = x_k`, empty hints;
* **infix operator**: `.binOp op a b` with `Convert.intBinOp o = some op.desc`, the left operand
  typed `i32`, empty hints;
* **rotation** (`Convert.intBinOp o = none`): the method call `a.rotl(b)` / `a.rotr(b)`, the
  receiver typed `i32`, empty outer hints;
* **block**: `.block none ⟨[], [i32]⟩ ⟨[j], l⟩`, one `LowTyped` body instruction, empty hints;
* **`if`**: `.if_ none ⟨[], [i32]⟩ ci ⟨[ai], la⟩ (some ⟨[bi], lb⟩)`, a `LowTyped` condition and
  one `LowTyped` instruction per branch, empty hints. Branches and conditions nest arbitrarily.

Locations and annotations are arbitrary, apart from the operand types the operators read.
`STree.depth` counts one per operator, block and `if`; it is the structural fuel budget.
`deeperState st` is the lowering state a block body or an `if` branch runs in: one label deeper. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower

/-- Nesting depth of an `STree`: one per operator, block and `if`. -/
def STree.depth : STree → Nat
  | .local _ => 0
  | .bin _ a b => max a.depth b.depth + 1
  | .blk e => e.depth + 1
  | .ite c a b => max c.depth (max a.depth b.depth) + 1

/-- The typed shape production lowering turns into `stTcode e` (all `i32`). -/
inductive STree.LowTyped (T : Typing) : STree → TypedInstr → Prop
  | param (k : Fin 2) (x : Ident) (a : Annot) (h : Hints)
      (hx : x.desc = Convert.localName k.val) (hh : Lower.Hints.isEmpty h = true) :
      STree.LowTyped T (.local k) (.mk (.get x) a h)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : STree) (op : Located BinOp) (ta tb : TypedInstr)
      (an : Annot) (h : Hints) (hop : Convert.intBinOp o = some op.desc)
      (hh : Lower.Hints.isEmpty h = true) (hT : T.valType? ta = some (ival .i32))
      (ha : STree.LowTyped T a ta) (hb : STree.LowTyped T b tb) :
      STree.LowTyped T (.bin o a b) (.mk (.binOp op ta tb) an h)
  | rot (o : Silmaril.Wasm.IntBinOp) (a b : STree) (m : Ident) (ta tb : TypedInstr) (am an : Annot)
      (hm h : Hints) (hop : Convert.intBinOp o = none) (hmn : m.desc = rotName o)
      (hh : Lower.Hints.isEmpty h = true) (hT : T.valType? ta = some (ival .i32))
      (ha : STree.LowTyped T a ta) (hb : STree.LowTyped T b tb) :
      STree.LowTyped T (.bin o a b) (.mk (.call (.mk (.structGet ta m) am hm) [tb]) an h)
  | blk (e : STree) (j : TypedInstr) (l : Loc) (a : Annot) (h : Hints)
      (hh : Lower.Hints.isEmpty h = true) (hj : STree.LowTyped T e j) :
      STree.LowTyped T (.blk e)
        (.mk (.block none ⟨[], [Convert.numType (.int .i32)]⟩ ⟨[j], l⟩) a h)
  | ite (c a b : STree) (ci ai bi : TypedInstr) (la lb : Loc) (an : Annot) (h : Hints)
      (hh : Lower.Hints.isEmpty h = true)
      (hc : STree.LowTyped T c ci) (ha : STree.LowTyped T a ai) (hb : STree.LowTyped T b bi) :
      STree.LowTyped T (.ite c a b)
        (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ci ⟨[ai], la⟩ (some ⟨[bi], lb⟩)) an h)


/-- The state a block body or an `if` branch is lowered in: one label deeper. -/
def deeperState (st : LState) : LState :=
  { st with retLabel := st.retLabel.map fun (r, d) => (r, d + 1) }

end Silmaril.Wasm.Wax.Full.Decompile.Param
