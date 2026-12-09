module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerCall.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerFunc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Thms
import Silmaril.Wasm.Wax.Full.Compile.Lower.Total.Thms

@[expose] public section

/-! # Proofs: production lowering of a `LowTyped` body to the tree's code -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## Literal leaves at any positive fuel -/

theorem lowerAt_int_i32 (lanes : List LowerLane) (n : Nat) (T : Typing) (st : LState)
    (s : String) (a : Annot) (h : Hints) (hh : Hints.isEmpty h = true)
    (hT : T.valType? (.mk (.int s) a h) = some .i32) :
    ((lowerAt lanes (n + 1) (.mk (.int s) a h)).run T).run st = .ok ([.const (.i32 s)], st) := by
  simp only [lowerAt, lowerDescWith, Instr.desc, operandType, attachHintsLast, Instr.hints, hh,
    ite_true]
  simp [ReaderT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind,
    StateT.bind, pure, ReaderT.pure, StateT.pure, StateT.run, Except.bind, Except.pure, hT,
    Lower.const, liftE, readThe]

theorem lowerAt_negInt_i32 (lanes : List LowerLane) (n : Nat) (T : Typing) (st : LState)
    (s : String) (op : Located UnOp) (a ai : Annot) (h hi : Hints)
    (hop : op.desc = .neg) (hh : Hints.isEmpty h = true)
    (hT : T.valType? (.mk (.int s) ai hi) = some .i32) (hfit : negFits 32 s = true) :
    ((lowerAt lanes (n + 1) (.mk (.unOp op (.mk (.int s) ai hi)) a h)).run T).run st =
      .ok ([.const (.i32 ("-" ++ s))], st) := by
  obtain ⟨d, l⟩ := op
  simp only at hop
  subst hop
  simp only [lowerAt, lowerDescWith, Instr.desc, operandType, attachHintsLast, Instr.hints, hh,
    ite_true]
  simp [ReaderT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind,
    StateT.bind, pure, ReaderT.pure, StateT.pure, StateT.run, Except.bind, Except.pure, hT, hfit,
    Lower.const, liftE, readThe]

theorem lowerAt_typedIntLit (lanes : List LowerLane) (n : Nat) (T : Typing) (st : LState)
    (b : BitVec 32) (op : Located UnOp) (a ai : Annot) (h hi : Hints)
    (hop : op.desc = .neg) (hh : Hints.isEmpty h = true)
    (hT : T.valType? (typedIntLeaf b a ai h hi) = some .i32) :
    ((lowerAt lanes (n + 1) (typedIntLit b op a ai h hi)).run T).run st =
      .ok ([.const (.i32 (Literal.intSpelling b))], st) := by
  unfold typedIntLit Literal.intSpelling
  unfold typedIntLeaf at hT ⊢
  by_cases hb : b.toInt < 0
  · simp only [hb, ite_true] at hT ⊢
    exact lowerAt_negInt_i32 lanes n T st _ op a ai h hi hop hh hT
      (Literal.negFits_neg (by decide) (by decide) b hb)
  · simp only [hb, ite_false] at hT ⊢
    exact lowerAt_int_i32 lanes n T st _ a h hh hT

theorem lowerAt_typedI64Lit (lanes : List LowerLane) (n : Nat) (T : Typing) (st : LState)
    (b : BitVec 64) (op : Located UnOp) (a ai ac : Annot) (h hi hc : Hints)
    (hop : op.desc = .neg) (hh : Hints.isEmpty h = true) (hhc : Hints.isEmpty hc = true)
    (hT : T.valType? (typedI64Leaf b a ai h hi) = some .i64) :
    ((lowerAt lanes (n + 2) (typedI64Lit b op a ai ac h hi hc)).run T).run st =
      .ok ([.const (.i64 (Literal.intSpelling b))], st) := by
  unfold typedI64Lit
  apply lowerAt_ascribed lanes (n + 1) T st _ .i64 ac hc hhc
  unfold typedI64Inner Literal.intSpelling
  unfold typedI64Leaf at hT ⊢
  by_cases hb : b.toInt < 0
  · simp only [hb, ite_true] at hT ⊢
    exact lowerAt_negInt_i64 lanes n T st _ op a ai h hi hop hh hT
      (Literal.negFits_neg (by decide) (by decide) b hb)
  · simp only [hb, ite_false] at hT ⊢
    exact lowerAt_int_i64 lanes n T st _ a h hh hT

/-! ## Rotation method nodes -/

/-- A rotation method call `a.m(b)`, as elaboration types `a.rotl(b)` and `a.rotr(b)`. -/
abbrev rcall (ta tb : TypedInstr) (m : Ident) (am an : Annot) (hm h : Hints) : TypedInstr :=
  .mk (.call (.mk (.structGet ta m) am hm) [tb]) an h

variable (ta tb : TypedInstr) (m : Ident) (am an : Annot) (hm h : Hints) (hk : LowerHooks)

theorem control_rot : Control.lane.run hk (rcall ta tb m am an hm h) = pure none := rfl

theorem methodInstr_rot (o : Silmaril.Wasm.IntBinOp) (hop : Convert.intBinOp o = none)
    (t : Silmaril.Wasm.IntType) :
    Methods.methodInstr (rotName o) (ival t) = some (.binOp (tnum t o)) := by
  cases o <;> simp [Convert.intBinOp] at hop <;> cases t <;> rfl

theorem numericMethods_rot (o : Silmaril.Wasm.IntBinOp) :
    Methods.numericMethods.contains (rotName o) = true := by
  unfold rotName; split <;> decide

/-- The numeric-methods lane on a rotation node, from its hooks' results on both operands. -/
theorem methods_rot (o : Silmaril.Wasm.IntBinOp) (hop : Convert.intBinOp o = none)
    (hmn : m.desc = rotName o) (t : Silmaril.Wasm.IntType) (T : Typing) (st : LState)
    (hT : T.valType? ta = some (ival t)) (ca cb : List Target.TInstr)
    (ea : ((hk.lowerInstr ta).run T).run st = .ok (ca, st))
    (eb : ((hk.lowerInstr tb).run T).run st = .ok (cb, st)) :
    ((Methods.lane.run hk (rcall ta tb m am an hm h)).run T).run st =
      .ok (some (ca ++ cb ++ [.binOp (tnum t o)]), st) := by
  have hi := methodInstr_rot o hop t
  have hn := numericMethods_rot o
  rw [← hmn] at hi hn
  simp only [ReaderT.run, StateT.run] at ea eb
  cases t <;>
  simp_all [Methods.lane, Methods.lowerLane, Instr.desc, ival, ReaderT.run, StateT.run,
    read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe, pure, ReaderT.pure,
    StateT.pure, Except.pure, Except.bind, bind, ReaderT.bind, StateT.bind, operandType,
    List.mapM_cons, List.mapM_nil]

/-- **A rotation node**: the receiver and the argument at fuel `n`, then the rotation. -/
theorem lowerAt_rot (L : GC.LEnv) (n : Nat) (o : Silmaril.Wasm.IntBinOp)
    (hop : Convert.intBinOp o = none) (hmn : m.desc = rotName o) (t : Silmaril.Wasm.IntType)
    (hh : Hints.isEmpty h = true) (T : Typing) (st : LState)
    (hT : T.valType? ta = some (ival t)) (ca cb : List Target.TInstr)
    (ea : ((lowerAt (lanesWith L) n ta).run T).run st = .ok (ca, st))
    (eb : ((lowerAt (lanesWith L) n tb).run T).run st = .ok (cb, st)) :
    ((lowerAt (lanesWith L) (n + 1) (rcall ta tb m am an hm h)).run T).run st =
      .ok (ca ++ cb ++ [.binOp (tnum t o)], st) := by
  have e := methods_rot ta tb m am an hm h (lowerHooksOf (lowerAt (lanesWith L) n)) o hop hmn t
    T st hT ca cb ea eb
  simp only [ReaderT.run, StateT.run, lanesWith] at e
  simp only [lowerAt, lowerDescWith, Instr.desc, lanesWith, List.forIn_cons, control_rot,
    pure_bind]
  simp [ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe,
    liftE, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, bind, ReaderT.bind,
    StateT.bind, e, attachHintsLast, Instr.hints, hh]

/-! ## The whole tree -/

/-- Empty hints are the default hints. -/
theorem hints_eq_empty (h : Hints) (hh : Hints.isEmpty h = true) : h = {} := by
  obtain ⟨b, f, t⟩ := h
  simp only [Hints.isEmpty, Bool.and_eq_true, Option.isNone_iff_eq_none] at hh
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
  rfl

theorem tcode_lit32 (b : BitVec 32) :
    (KTree.lit (t := .i32) b).tcode = [.const (.i32 (Literal.intSpelling b))] := rfl

theorem tcode_lit64 (b : BitVec 64) :
    (KTree.lit (t := .i64) b).tcode = [.const (.i64 (Literal.intSpelling b))] := rfl

/-- **The traversal.** A `LowTyped` body lowers to the tree's code at any fuel above its depth
plus two, leaving the state unchanged. -/
theorem lowerAt_lowTyped (L : GC.LEnv) (T : Typing) (st : LState)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (hremap : ∀ x, T.info.remap x = x) {t : Silmaril.Wasm.IntType} {c : KTree t}
    {ti : TypedInstr} (hty : KTree.LowTyped T t c ti) :
    ∀ n, c.depth + 2 ≤ n →
      ((lowerAt (lanesWith L) n ti).run T).run st = .ok (c.tcode, st) := by
  induction hty with
  | param k x a h hx hh =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hw : st.locals.lookup x.desc = some (Convert.localName k.val) := hx ▸ hloc k
    simp only [lowerAt, lowerDescWith, Instr.desc, Instr.hints, attachHintsLast, hh]
    simp [ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read,
      readThe, liftE, pure, ReaderT.pure, StateT.pure, StateT.get, Except.pure, Except.bind, bind,
      ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get, liftM, monadLift,
      MonadLift.monadLift, MonadLiftT.monadLift, hw, KTree.tcode]
  | lit32 b op a ai h hi hop hh hT =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [tcode_lit32]
    exact lowerAt_typedIntLit _ n T st b op a ai h hi hop hh hT
  | lit64 b op a ai ac h hi hc hop hh hhc hT =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp only [KTree.depth] at hn; omega⟩
    rw [tcode_lit64]
    exact lowerAt_typedI64Lit _ n T st b op a ai ac h hi hc hop hh hhc hT
  | @bin u o a b op ta tb an h hop hh hT _ _ iha ihb =>
    intro n hn
    simp only [KTree.depth] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ea := iha n (by omega)
    have eb := ihb n (by omega)
    simp only [ReaderT.run, StateT.run] at ea eb
    simp only [lowerAt, lowerDescWith, Instr.desc, Instr.hints, attachHintsLast, hh]
    have hbo := binop_intBinOp o op.desc hop u
    cases u <;>
    simp_all [ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read,
      readThe, liftE, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, bind,
      ReaderT.bind, StateT.bind, operandType, KTree.tcode, ival]
  | rot o a b m ta tb am an hm h hop hmn hh hT _ _ iha ihb =>
    intro n hn
    simp only [KTree.depth] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact lowerAt_rot ta tb m am an hm h L n o hop hmn _ hh T st hT _ _
      (iha n (by omega)) (ihb n (by omega))
  | call j a b l am an hm h ta tb hc hh _ _ iha ihb =>
    obtain rfl := hints_eq_empty h hh
    intro n hn
    simp only [KTree.depth] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ea := iha n (by omega)
    have eb := ihb n (by omega)
    rw [lowerAt_directCall_tcall L n j l am hm [ta, tb] an hc T hremap st]
    simp only [ReaderT.run, StateT.run] at ea eb
    simp [List.mapM_cons, List.mapM_nil, ReaderT.run, StateT.run, bind, ReaderT.bind,
      StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, ea, eb, Except.map,
      KTree.tcode]

theorem lowerWith_lowTyped_total (L : GC.LEnv) (T : Typing) (st : LState)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (hremap : ∀ x, T.info.remap x = x) {t : Silmaril.Wasm.IntType} {c : KTree t}
    {ti : TypedInstr} (hty : KTree.LowTyped T t c ti) :
    ((lowerWith (lanesWith L) ti).run T).run st = .ok (c.tcode, st) := by
  rw [← Lower.Total.lowerAt_lanesWith L (c.depth + 2) ti]
  exact lowerAt_lowTyped L T st hloc hremap hty _ le_rfl

/-! ## From the driver's entry state to `KFnLowers` -/

/-- The lowering entry state of a located two-parameter signature. -/
abbrev kEntry (t : Silmaril.Wasm.IntType) (L : KFnLocs) : LState :=
  Fragment.lowerEntry none
    [⟨(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int t)), L.p0⟩,
     ⟨(some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int t)), L.p1⟩]

theorem kEntry_eq (t : Silmaril.Wasm.IntType) (L : KFnLocs) :
    kEntry t L = Fragment.lowerEntry none (treeSign t).params := rfl

theorem kEntry_lookup (t : Silmaril.Wasm.IntType) (L : KFnLocs) (k : Fin 2) :
    (kEntry t L).locals.lookup (Convert.localName k.val) = some (Convert.localName k.val) := by
  rw [kEntry_eq]; exact lowerEntry_treeSign_lookup t k

theorem kEntry_allocated (t : Silmaril.Wasm.IntType) (L : KFnLocs) :
    (kEntry t L).allocated = [] := rfl

/-- The singleton typed body, run from the entry state. -/
theorem mapM_lowTyped (L' : GC.LEnv) (T : Typing) (hremap : ∀ x, T.info.remap x = x)
    {t : Silmaril.Wasm.IntType} {c : KTree t} {ti : TypedInstr} (hty : KTree.LowTyped T t c ti)
    (L : KFnLocs) :
    (([ti].mapM (lowerWith (lanesWith L'))).run T).run (kEntry t L) =
      .ok ([c.tcode], kEntry t L) := by
  have h := lowerWith_lowTyped_total L' T _ (kEntry_lookup t L) hremap hty
  simp only [ReaderT.run, StateT.run] at h
  simp [List.mapM_cons, List.mapM_nil, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, h]

/-- **`KFnLowers` from elaboration to a `LowTyped` body.** -/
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
  kFnLowers_of C E i t c name L hremap [ti] store [c.tcode] (kEntry t L) hel
    (hl ▸ mapM_lowTyped L' _ hremap hty L) (by simp) (kEntry_allocated t L)

theorem kFnLowers_of_elabsTo_total (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (i : Nat) (f : KFn)
    (name : String) (L : KFnLocs) (L' : GC.LEnv) (hl : C.lanes = lanesWith L')
    (hremap : ∀ n, C.info.remap n = n) (hE : KFnElabsTo C E f L) : KFnLowers C E i f name L := by
  obtain ⟨t, c⟩ := f
  obtain ⟨ti, store, hel, hty⟩ := hE
  exact kFnLowers_of_lowTyped_total C E i t c name L L' hl hremap ti store hel hty

theorem lowerKTrees_of_elabsTo_total (fs : List (String × KFn)) (hnd : (fs.map Prod.fst).Nodup)
    (hE : ∀ T0 T1 Ls, Ls.length = fs.length → BodiesOk fs Ls →
      ∀ y ∈ fs.zipIdx.zip Ls,
        KFnElabsTo (kFieldCtxAt fs T0 T1 Ls) (kEnvAt fs T0 T1 Ls) y.1.1.2 y.2) :
    Task.lowerKTrees fs :=
  lowerKTrees_of fs hnd fun T0 T1 Ls hlen hB y hy =>
    kFnLowers_of_elabsTo_total _ _ _ _ _ _ _ rfl (remap_kFieldCtxAt fs T0 T1 Ls)
      (hE T0 T1 Ls hlen hB y hy)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody
