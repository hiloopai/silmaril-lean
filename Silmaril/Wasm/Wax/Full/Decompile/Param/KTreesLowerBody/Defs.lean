module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLit.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs

/-! # The typed body that lowers to a `KTree`'s code

`KTree.LowTyped T t c ti` says the typed instruction `ti` has the shape production lowering
needs to emit exactly `c.tcode`, under the typing `T`. It is the lowering side's contract with
body elaboration: whatever elaboration produces, it suffices to show it is `LowTyped`. Node by
node:
* **parameter** `x_k`: a `.get x` with `x.desc = x_k`, empty hints;
* **literal**: the typed decompiler literals `typedIntLit` (`i32`) and `typedI64Lit` (`i64`),
  with the `.int` leaf typed at the literal's width and empty outer hints;
* **infix operator**: `.binOp op a b` with `Convert.intBinOp o = some op.desc`, the left
  operand typed `ival t`, empty hints;
* **rotation** (`Convert.intBinOp o = none`): the method call `a.rotl(b)` / `a.rotr(b)`, a
  `.call` of a `.structGet a m` callee with `m.desc = rotName o` (`OpTreeParse`'s name), the
  receiver typed `ival t`, empty outer hints;
* **call** `call j a b`: `.call` of the callee `.get ⟨f_j, _⟩` annotated without cells, with
  arguments `[a, b]` and empty outer hints.
Locations, annotations other than the call callee's cells, and hints of inner nodes the
dispatcher does not read are arbitrary.

`KTree.depth` is the operator and call nesting depth; leaves have depth `0`.

`KFnElabsTo C E f L` is **the elaboration-side premise** of one function, the part body
elaboration owns: production elaboration of the located body, in the driver's environment and
configuration, returns a single typed instruction that is `LowTyped` under the store it returns.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The operator and call nesting depth of a tree. -/
def KTree.depth {t : Silmaril.Wasm.IntType} : KTree t → Nat
  | .param _ => 0
  | .lit _ => 0
  | .bin _ a b => max a.depth b.depth + 1
  | .call _ a b => max a.depth b.depth + 1

/-- `ti` is a typed body of `c` in the shape production lowering turns into `c.tcode`. -/
inductive KTree.LowTyped (T : Typing) :
    (t : Silmaril.Wasm.IntType) → KTree t → TypedInstr → Prop
  | param {t : Silmaril.Wasm.IntType} (k : Fin 2) (x : Ident) (a : Annot) (h : Hints)
      (hx : x.desc = Convert.localName k.val) (hh : Lower.Hints.isEmpty h = true) :
      KTree.LowTyped T t (.param k) (.mk (.get x) a h)
  | lit32 (b : BitVec 32) (op : Located UnOp) (a ai : Annot) (h hi : Hints)
      (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
      (hT : T.valType? (typedIntLeaf b a ai h hi) = some .i32) :
      KTree.LowTyped T .i32 (.lit b) (typedIntLit b op a ai h hi)
  | lit64 (b : BitVec 64) (op : Located UnOp) (a ai ac : Annot) (h hi hc : Hints)
      (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
      (hhc : Lower.Hints.isEmpty hc = true)
      (hT : T.valType? (typedI64Leaf b a ai h hi) = some .i64) :
      KTree.LowTyped T .i64 (.lit b) (typedI64Lit b op a ai ac h hi hc)
  | bin {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntBinOp) (a b : KTree t)
      (op : Located BinOp) (ta tb : TypedInstr) (an : Annot) (h : Hints)
      (hop : Convert.intBinOp o = some op.desc) (hh : Lower.Hints.isEmpty h = true)
      (hT : T.valType? ta = some (ival t))
      (ha : KTree.LowTyped T t a ta) (hb : KTree.LowTyped T t b tb) :
      KTree.LowTyped T t (.bin o a b) (.mk (.binOp op ta tb) an h)
  | rot {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntBinOp) (a b : KTree t) (m : Ident)
      (ta tb : TypedInstr) (am an : Annot) (hm h : Hints)
      (hop : Convert.intBinOp o = none) (hmn : m.desc = rotName o)
      (hh : Lower.Hints.isEmpty h = true) (hT : T.valType? ta = some (ival t))
      (ha : KTree.LowTyped T t a ta) (hb : KTree.LowTyped T t b tb) :
      KTree.LowTyped T t (.bin o a b) (.mk (.call (.mk (.structGet ta m) am hm) [tb]) an h)
  | call {t : Silmaril.Wasm.IntType} (j : Nat) (a b : KTree t) (l : Loc) (am an : Annot)
      (hm h : Hints) (ta tb : TypedInstr) (hc : am.cells.isEmpty = true)
      (hh : Lower.Hints.isEmpty h = true)
      (ha : KTree.LowTyped T t a ta) (hb : KTree.LowTyped T t b tb) :
      KTree.LowTyped T t (.call j a b)
        (.mk (.call (.mk (.get ⟨Convert.funcName j, l⟩) am hm) [ta, tb]) an h)

/-- **The elaboration-side premise** of one function: elaboration returns one `LowTyped`
instruction. -/
def KFnElabsTo (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (f : KFn) (L : KFnLocs) : Prop :=
  ∃ (ti : TypedInstr) (store : Elab.Store),
    Elab.run { E with globals := [] }
      (Elab.elabFuncWith C.cfg
        [(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int f.1)),
         (some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int f.1))]
        [Convert.numType (.int f.1)] L.body L.field none) = .ok ([ti], store) ∧
    KTree.LowTyped ⟨store, { C.info with sideRemap := fun _ _ => none }⟩ f.1 f.2 ti

end Silmaril.Wasm.Wax.Full.Decompile.Param
