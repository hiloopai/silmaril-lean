module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerBody

/-! # Production body lowering for the `ktreesAst` profile, and `Task.lowerKTrees` from
elaboration

This is the typed-body lowering half of `KFnLowers`: production `Lower.lowerAt` over the
registered lanes turns any `LowTyped` body of a tree `c` into exactly `c.tcode`.

**The node steps** (each at production `lowerAt`, any typing and lowering state):
* literals at any positive fuel: `lowerAt_typedIntLit` (`i32`, fuel `n + 1`) and
  `lowerAt_typedI64Lit` (`i64`, fuel `n + 2`, the ascription plus the literal). Both widths
  cover every bit pattern, the signed minimum included;
* rotations (`lowerAt_rot`): the control lane declines a method call, the numeric-methods lane
  lowers the receiver and the argument and emits `rotl` / `rotr` at the receiver's type;
* calls are `KTreesLowerCall.lowerAt_directCall_tcall`; parameters and infix operators are
  stepped in the traversal's proof.

**The traversal** (`lowerAt_lowTyped`). If both parameter names are bound to themselves in the
lowering state and the remap is the identity, a `LowTyped` body of `c` lowers to `c.tcode` at
every fuel `n ≥ c.depth + 2`, and the state is unchanged, so no local is allocated.

**Production lowering** (`lowerWith_lowTyped_total`). For the registered lanes,
`Lower.Total.lowerAt_lanesWith` identifies `lowerAt` at any fuel with `lowerWith`.
Taking `n = c.depth + 2` proves the same code and state equation at every tree depth.

The per-function lemmas lift this equation to `KFnLowers`. With distinct export names
and `KFnElabsTo` at every location assignment satisfying `BodiesOk`,
`lowerKTrees_of_elabsTo_total` gives `Task.lowerKTrees fs`. The earlier statements
retain their depth arguments for compatibility.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower

/-- The typed `i32` literal at any positive fuel. -/
theorem lowerAt_typedIntLit (lanes : List LowerLane) (n : Nat) (T : Typing) (st : LState)
    (b : BitVec 32) (op : Located UnOp) (a ai : Annot) (h hi : Hints)
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : T.valType? (typedIntLeaf b a ai h hi) = some .i32) :
    ((lowerAt lanes (n + 1) (typedIntLit b op a ai h hi)).run T).run st =
      .ok ([.const (.i32 (Literal.intSpelling b))], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.lowerAt_typedIntLit lanes n T st b op a ai
    h hi hop hh hT

/-- The typed `i64` literal at any fuel of at least two. -/
theorem lowerAt_typedI64Lit (lanes : List LowerLane) (n : Nat) (T : Typing) (st : LState)
    (b : BitVec 64) (op : Located UnOp) (a ai ac : Annot) (h hi hc : Hints)
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hhc : Lower.Hints.isEmpty hc = true)
    (hT : T.valType? (typedI64Leaf b a ai h hi) = some .i64) :
    ((lowerAt lanes (n + 2) (typedI64Lit b op a ai ac h hi hc)).run T).run st =
      .ok ([.const (.i64 (Literal.intSpelling b))], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.lowerAt_typedI64Lit lanes n T st b op a ai
    ac h hi hc hop hh hhc hT

/-- **A rotation node** `a.rotl(b)` / `a.rotr(b)`: the receiver and the argument at fuel `n`,
then the rotation at the receiver's type. -/
theorem lowerAt_rot (L : GC.LEnv) (n : Nat) (o : Silmaril.Wasm.IntBinOp)
    (hop : Convert.intBinOp o = none) (ta tb : TypedInstr) (m : Ident) (am an : Annot)
    (hm h : Hints) (hmn : m.desc = rotName o) (t : Silmaril.Wasm.IntType)
    (hh : Lower.Hints.isEmpty h = true) (T : Typing) (st : LState)
    (hT : T.valType? ta = some (ival t)) (ca cb : List Target.TInstr)
    (ea : ((lowerAt (lanesWith L) n ta).run T).run st = .ok (ca, st))
    (eb : ((lowerAt (lanesWith L) n tb).run T).run st = .ok (cb, st)) :
    ((lowerAt (lanesWith L) (n + 1) (.mk (.call (.mk (.structGet ta m) am hm) [tb]) an h)).run
        T).run st =
      .ok (ca ++ cb ++ [.binOp (tnum t o)], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.lowerAt_rot ta tb m am an hm h L n o hop
    hmn t hh T st hT ca cb ea eb

/-- **The traversal**: a `LowTyped` body lowers to the tree's code, state unchanged, at every
fuel `n ≥ c.depth + 2`. -/
theorem lowerAt_lowTyped (L : GC.LEnv) (T : Typing) (st : LState)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (hremap : ∀ x, T.info.remap x = x) {t : Silmaril.Wasm.IntType} {c : KTree t}
    {ti : TypedInstr} (hty : KTree.LowTyped T t c ti) (n : Nat) (hn : c.depth + 2 ≤ n) :
    ((lowerAt (lanesWith L) n ti).run T).run st = .ok (c.tcode, st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.lowerAt_lowTyped L T st hloc hremap hty
    n hn

/-- Production lowering emits the tree's code and preserves the state at any depth. -/
theorem lowerWith_lowTyped_total (L : GC.LEnv) (T : Typing) (st : LState)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (hremap : ∀ x, T.info.remap x = x) {t : Silmaril.Wasm.IntType} {c : KTree t}
    {ti : TypedInstr} (hty : KTree.LowTyped T t c ti) :
    ((lowerWith (lanesWith L) ti).run T).run st = .ok (c.tcode, st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.lowerWith_lowTyped_total L T st hloc hremap
    hty

/-- An elaborated `LowTyped` body suffices for `KFnLowers`. -/
theorem kFnLowers_of_lowTyped_total (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (i : Nat)
    (t : Silmaril.Wasm.IntType) (c : KTree t) (name : String) (L : KFnLocs) (L' : GC.LEnv)
    (hl : C.lanes = lanesWith L') (hremap : ∀ n, C.info.remap n = n) (ti : TypedInstr)
    (store : Elab.Store)
    (hel : Elab.run { E with globals := [] }
      (Elab.elabFuncWith C.cfg
        [(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int t)),
         (some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int t))]
        [Convert.numType (.int t)] L.body L.field none) = .ok ([ti], store))
    (hty : KTree.LowTyped ⟨store, { C.info with sideRemap := fun _ _ => none }⟩ t c ti) :
    KFnLowers C E i ⟨t, c⟩ name L :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.kFnLowers_of_lowTyped_total C E i t c name
    L L' hl hremap ti store hel hty

/-- The per-function elaboration premise implies `KFnLowers`. -/
theorem kFnLowers_of_elabsTo_total (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (i : Nat) (f : KFn)
    (name : String) (L : KFnLocs) (L' : GC.LEnv) (hl : C.lanes = lanesWith L')
    (hremap : ∀ n, C.info.remap n = n) (hE : KFnElabsTo C E f L) : KFnLowers C E i f name L :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.kFnLowers_of_elabsTo_total C E i f name L
    L' hl hremap hE

/-- Distinct export names and elaboration at every parser location suffice for lowering. -/
theorem lowerKTrees_of_elabsTo_total (fs : List (String × KFn)) (hnd : (fs.map Prod.fst).Nodup)
    (hE : ∀ T0 T1 Ls, Ls.length = fs.length → BodiesOk fs Ls →
      ∀ y ∈ fs.zipIdx.zip Ls,
        KFnElabsTo (kFieldCtxAt fs T0 T1 Ls) (kEnvAt fs T0 T1 Ls) y.1.1.2 y.2) :
    Task.lowerKTrees fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.lowerKTrees_of_elabsTo_total fs hnd hE

/-! ## Compatibility with the bounded statements -/

theorem lowerWith_lowTyped (L : GC.LEnv) (T : Typing) (st : LState)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (hremap : ∀ x, T.info.remap x = x) {t : Silmaril.Wasm.IntType} {c : KTree t}
    {ti : TypedInstr} (hty : KTree.LowTyped T t c ti) (hd : c.depth + 2 ≤ Lower.dispatchFuel) :
    ((lowerWith (lanesWith L) ti).run T).run st = .ok (c.tcode, st) :=
  let _ := hd
  lowerWith_lowTyped_total L T st hloc hremap hty

theorem kFnLowers_of_lowTyped (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (i : Nat)
    (t : Silmaril.Wasm.IntType) (c : KTree t) (name : String) (L : KFnLocs) (L' : GC.LEnv)
    (hl : C.lanes = lanesWith L') (hremap : ∀ n, C.info.remap n = n) (ti : TypedInstr)
    (store : Elab.Store)
    (hel : Elab.run { E with globals := [] }
      (Elab.elabFuncWith C.cfg
        [(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int t)),
         (some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int t))]
        [Convert.numType (.int t)] L.body L.field none) = .ok ([ti], store))
    (hty : KTree.LowTyped ⟨store, { C.info with sideRemap := fun _ _ => none }⟩ t c ti)
    (hd : c.depth + 2 ≤ Lower.dispatchFuel) :
    KFnLowers C E i ⟨t, c⟩ name L :=
  let _ := hd
  kFnLowers_of_lowTyped_total C E i t c name L L' hl hremap ti store hel hty

theorem kFnLowers_of_elabsTo (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (i : Nat) (f : KFn)
    (name : String) (L : KFnLocs) (L' : GC.LEnv) (hl : C.lanes = lanesWith L')
    (hremap : ∀ n, C.info.remap n = n) (hE : KFnElabsTo C E f L)
    (hd : f.2.depth + 2 ≤ Lower.dispatchFuel) : KFnLowers C E i f name L :=
  let _ := hd
  kFnLowers_of_elabsTo_total C E i f name L L' hl hremap hE

theorem lowerKTrees_of_elabsTo (fs : List (String × KFn)) (hnd : (fs.map Prod.fst).Nodup)
    (hd : ∀ p ∈ fs, p.2.2.depth + 2 ≤ Lower.dispatchFuel)
    (hE : ∀ T0 T1 Ls, Ls.length = fs.length → BodiesOk fs Ls →
      ∀ y ∈ fs.zipIdx.zip Ls,
        KFnElabsTo (kFieldCtxAt fs T0 T1 Ls) (kEnvAt fs T0 T1 Ls) y.1.1.2 y.2) :
    Task.lowerKTrees fs :=
  let _ := hd
  lowerKTrees_of_elabsTo_total fs hnd hE

end Silmaril.Wasm.Wax.Full.Decompile.Param
