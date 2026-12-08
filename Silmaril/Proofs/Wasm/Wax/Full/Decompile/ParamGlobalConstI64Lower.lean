module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFunc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstElabFrame.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64ElabFrame.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ResolveI64.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.GetGlobal.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.FuncOwner.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Check.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.InstrItems

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: production lowering and resolve of the located `i64` constant-global module

The `i64` port of the `i32` lane's `ParamGlobalConst{InitElab, GetElab, FieldAt, Func, Passes,
FieldPasses, Module, Resolve}`, step for step:
1. checked elaboration of the initializer `intLitAt64 b …` against `i64`. The only new case: a
   magnitude above `0xFFFFFFFF` is a `.largeInt` literal, which `check` settles to `i64` like a
   `.number` one;
2. `Check.constant` on the typed initializer, and its lowering to `i64.const (intSpelling b)`;
3. the production `.global` step for an `i64` annotation (the `i32` lane has
   `GlobalStep.lowerField_global_i32`; this is its `i64` instance);
4. elaboration of the body `g_0` against `() → i64`, and the function step;
5. the two field passes, the post-pass, and `lowerModuleAll`;
6. production `resolveToCore` of `gConstI64Lowered (intSpelling b)`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Lower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## 1. Checked elaboration of the initializer -/

theorem intType_cases {n : Nat} (h : n < 2 ^ 64) :
    Elab.Literal.intType (toString n) = .number ∨
      Elab.Literal.intType (toString n) = .largeInt := by
  unfold Elab.Literal.intType
  rw [Silmaril.Wasm.Wax.Full.Decompile.Literal.int64_repr h]
  by_cases hn : n > 0xFFFFFFFF <;> simp [hn]

theorem elabAt_succ (cfg : Config) (n : Nat) :
    elabAt cfg (n + 1) = elabDescWith cfg (elabAt cfg n) (elabCheckedAt cfg n) := by
  funext i; rw [elabAt]

theorem checked_int (fr : List (String × String × Bool)) (cd : Bool) (s : String) (lo : Loc)
    (h : Hints) (env : ModuleEnv)
    (ht : Elab.Literal.intType s = .number ∨ Elab.Literal.intType s = .largeInt) :
    ((elabCheckedWith (configWith fr cd) ⟨.i64, none⟩ (.mk (.int s) lo h)).run env).run {} =
      .ok (.mk (.int s) ⟨#[0], lo⟩ h, gConstI64InitState) := by
  unfold elabCheckedWith
  rw [show Elab.dispatchFuel = 99998 + 1 + 1 from rfl, elabCheckedAt, elabAt_succ]
  rcases ht with ht | ht <;>
  · simp only [elabCheckedDescWith, elabDescWith, Instr.desc, ht]
    rfl

theorem checked_neg_int (fr : List (String × String × Bool)) (cd : Bool) (s : String)
    (lo lop li : Loc) (h hi : Hints) (env : ModuleEnv)
    (ht : Elab.Literal.intType s = .number ∨ Elab.Literal.intType s = .largeInt) :
    ((elabCheckedWith (configWith fr cd) ⟨.i64, none⟩
        (.mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) li hi)) lo h)).run env).run {} =
      .ok (.mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) ⟨#[0], li⟩ hi)) ⟨#[0], lo⟩ h,
        gConstI64InitState) := by
  unfold elabCheckedWith
  rw [show Elab.dispatchFuel = 99998 + 1 + 1 from rfl, elabCheckedAt, elabAt_succ,
    show (99998 : Nat) = 99997 + 1 from rfl, elabAt_succ]
  rcases ht with ht | ht <;>
  · simp only [elabCheckedDescWith, elabDescWith, Instr.desc, ht]
    rfl

theorem checked_intLitAt64 (fr : List (String × String × Bool)) (cd : Bool) (b : BitVec 64)
    (lo lop li : Loc) (env : ModuleEnv) :
    ((elabCheckedWith (configWith fr cd) ⟨.i64, none⟩ (intLitAt64 b lo lop li)).run env).run {} =
      .ok (typedI64Inner b ⟨.neg, lop⟩ ⟨#[0], lo⟩ ⟨#[0], li⟩ {} {}, gConstI64InitState) := by
  have h1 : b.toInt ≤ 2 ^ (64 - 1) - 1 := BitVec.toInt_le
  have h2 := BitVec.le_toInt (x := b)
  unfold intLitAt64 typedI64Inner typedI64Leaf
  by_cases hb : b.toInt < 0
  · simp only [hb, ↓reduceIte]
    exact checked_neg_int fr cd _ lo lop li {} {} env (intType_cases (by omega))
  · simp only [hb, ↓reduceIte]
    exact checked_int fr cd _ lo {} env (intType_cases (by omega))

theorem valType_leaf (info : TypeInfo) (b : BitVec 64) (lo li : Loc) :
    Typing.valType? ⟨gConstI64InitState.store, info⟩
      (typedI64Leaf b ⟨#[0], lo⟩ ⟨#[0], li⟩ {} {}) = some .i64 := by
  unfold typedI64Leaf
  split <;>
  · unfold Typing.valType? Typing.types
    simp [gConstI64InitState, Instr.info, Store.get, Store.find, Store.find.go,
      InferredType.default?, Typing.unpack]

/-! ## 2. `Check.constant` and lowering of the typed initializer -/

theorem constant_typedI64Inner (t : Typing) (globals : List (String × Bool)) (b : BitVec 64)
    (op : Located UnOp) (a ai : Annot) (h hi : Hints) (hop : op.desc = .neg) :
    Check.constant t globals (typedI64Inner b op a ai h hi) = .ok () := by
  unfold typedI64Inner typedI64Leaf
  split <;> simp [Check.constant_int, Check.constant_neg_int, hop]

theorem lowerWith_typedI64Inner (lanes : List Lower.LowerLane) (t : Typing) (st : Lower.LState)
    (b : BitVec 64) (op : Located UnOp) (a ai : Annot) (h hi : Hints)
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : t.valType? (typedI64Leaf b a ai h hi) = some .i64) :
    ((Lower.lowerWith lanes (typedI64Inner b op a ai h hi)).run t).run st =
      .ok ([.const (.i64 (Decompile.Literal.intSpelling b))], st) := by
  unfold Lower.lowerWith
  rw [show Lower.dispatchFuel = 99999 + 1 from rfl]
  unfold typedI64Inner Decompile.Literal.intSpelling
  unfold typedI64Leaf at hT ⊢
  by_cases hb : b.toInt < 0
  · simp only [hb, ite_true] at hT ⊢
    exact lowerAt_negInt_i64 lanes 99999 t st _ op a ai h hi hop hh hT
      (Decompile.Literal.negFits_neg (by decide) (by decide) b hb)
  · simp only [hb, ite_false] at hT ⊢
    exact lowerAt_int_i64 lanes 99999 t st _ a h hh hT

/-! ## 3. The `.global` step at `i64` -/

theorem lowerField_global_i64 (f : Located (ModuleField Loc)) (l : Loc) (n : Ident) (m : Bool)
    (init : Instr Loc) (st : FieldState) (C : FieldCtx)
    (hcond : C.opts.owners = none ∨ Conditions.instrItems init = [])
    (hforms : C.opts.collectForms = false)
    (j : TypedInstr) (s1 : Elab.State)
    (hel : ((elabCheckedWith C.cfg ⟨.i64, none⟩ init).run st.env).run {} = .ok (j, s1))
    (hconst : Check.constant ⟨s1.store, {}⟩ (st.env.globals.map fun (g, m, _) => (g, m)) j =
      .ok ())
    (code : List Target.TInstr) (ls : LState)
    (hlow : ((lowerWith C.lanes j).run ⟨s1.store, C.info⟩).run {} = .ok (code, ls)) :
    lowerField f l (.global n m (some .i64) init []) st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [(n.desc, m, .i64)] }
        defined := st.defined ++ [((n.desc, m, .i64), C.path)]
        out := st.out ++ [.global (some n.desc) (globalType C.info.remap m .i64) code []]
        prov := st.prov ++ [.leaf C.run] } := by
  rw [lowerField]
  have hc : (C.opts.owners.isSome && !(Conditions.instrItems init).isEmpty) = false := by
    rcases hcond with h | h <;> simp [h]
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hforms, Bool.false_and, Elab.run, liftDiag]
  have hconst' : Check.constant ⟨s1.store, {}⟩ (st.env.globals.map fun x => (x.1, x.2.1)) j =
      .ok () := by
    rw [← hconst]
  have hres := resolveValType_i64 st.env f.loc {}
  simp only [ReaderT.run, StateT.run] at hel hlow
  simp [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, hres, hel, get, getThe, MonadStateOf.get,
    MonadState.get, StateT.get, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    hconst', hlow, guardedExportFields, exports, Except.map, Except.mapError]

theorem instrItems_int (s : String) (l : Loc) :
    Conditions.instrItems (.mk (.int s) l {}) = [] :=
  Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
    (by simp [Conditions.instrChildren])

theorem instrItems_intLitAt64 (b : BitVec 64) (lo lop li : Loc) :
    Conditions.instrItems (intLitAt64 b lo lop li) = [] := by
  unfold intLitAt64
  split
  · exact Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
      (by simp [Conditions.instrChildren, instrItems_int])
  · exact instrItems_int _ _

/-- The located global field's step, every premise discharged except the registry config. -/
theorem globalStep (b : BitVec 64) (ls : ConstLocs) (gl : GReadLocs) (st : FieldState)
    (C : FieldCtx) (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = configWith fr cd) (hforms : C.opts.collectForms = false) :
    lowerLocatedRec ⟨.global ⟨"g_0", gl.gId⟩ false (some .i64) (intLitAt64 b ls.lo ls.lop ls.li) [],
        gl.gField⟩ st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [("g_0", false, .i64)] }
        defined := st.defined ++ [(("g_0", false, .i64), C.path)]
        out := st.out ++ [.global (some "g_0") ⟨false, .i64⟩
          [.const (.i64 (Decompile.Literal.intSpelling b))] []]
        prov := st.prov ++ [.leaf C.run] } := by
  rw [lowerLocatedRec]
  exact lowerField_global_i64 _ _ ⟨"g_0", gl.gId⟩ false _ st C
    (.inr (instrItems_intLitAt64 b _ _ _)) hforms _ gConstI64InitState
    (by rw [hcfg]; exact checked_intLitAt64 fr cd b _ _ _ st.env)
    (constant_typedI64Inner _ _ b _ _ _ _ _ rfl) _ _
    (lowerWith_typedI64Inner C.lanes _ {} b _ _ _ _ _ rfl rfl (valType_leaf C.info b _ _))

/-! ## 4. The body `g_0` against `() → i64`, and the function step -/

theorem elabDesc_get_global (cfg : Config) (rec : Instr Loc → ElabM TypedInstr)
    (chk : IValType → Instr Loc → ElabM TypedInstr) (x : Ident) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (m : Bool)
    (hl : st.locals.lookup x.desc = none) (hg : env.globals.lookup x.desc = some (m, .i64)) :
    ((elabDescWith cfg rec chk (.mk (.get x) loc hints)).run env).run st =
      .ok (.mk (.get x) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with
          nodes := st.store.nodes.push (Node.root (.valtype ⟨.i64, none⟩)) } }) := by
  have hres := resolveValType_i64 env x.loc st
  simp only [elabDescWith, Instr.desc, Instr.info, Instr.hints]
  simp [resolveVariable, hl, hg, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get,
    StateT.get, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe, hres, fresh,
    Store.make, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, liftM, monadLift,
    MonadLift.monadLift, MonadLiftT.monadLift, annot]

theorem elabWith_get_global (cfg : Config) (x : Ident) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (st : State) (m : Bool)
    (hl : st.locals.lookup x.desc = none) (hg : env.globals.lookup x.desc = some (m, .i64)) :
    ((elabWith cfg (.mk (.get x) loc hints)).run env).run st =
      .ok (.mk (.get x) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with
          nodes := st.store.nodes.push (Node.root (.valtype ⟨.i64, none⟩)) } }) := by
  rw [elabWith, show Elab.dispatchFuel = 99999 + 1 from rfl, elabAt]
  exact elabDesc_get_global cfg _ _ x loc hints env st m hl hg

theorem checkValues_i64_i64 (cfg : Config) (env : ModuleEnv) (loc : Loc) (s : State)
    (hs : s.store = gConstI64Store) :
    ((checkValues (mkHooks cfg) loc #[1] #[0]).run env).run s = .ok ((), s) := by
  cases s with
  | mk store locals labels returns reachable uninit holes blockArgs seqUninit replayed unfilled =>
    cases hs
    rfl

theorem seq_single_get (cfg : Config) (x : Ident) (loc : Loc) (hints : Hints)
    (env : ModuleEnv) (m : Bool) (hg : env.globals.lookup x.desc = some (m, .i64)) :
    ∃ s2, ((seqWith (elabWith cfg) [.mk (.get x) loc hints]
      (some (⟨.i64, none⟩, elabCheckedWith cfg))).run env).run constI64ElabSeqState =
      .ok (([.mk (.get x) ⟨#[1], loc⟩ hints], #[1], true), s2) ∧
      s2.store = gConstI64Store ∧ s2.labels = constI64ElabSeqState.labels := by
  let st := constI64ElabSeqState
  let prep : State := { st with reachable := true, holes := [], blockArgs := #[] }
  let st' : State := { prep with store := { prep.store with
    nodes := prep.store.nodes.push (Node.root (.valtype ⟨.i64, none⟩)) } }
  have hj : ((elabWith cfg (.mk (.get x) loc hints)).run env).run prep =
      .ok (.mk (.get x) ⟨#[1], loc⟩ hints, st') :=
    elabWith_get_global cfg x loc hints env prep m rfl hg
  have hseq := seqWith_single (elabWith cfg) (.mk (.get x) loc hints)
    (some (⟨.i64, none⟩, elabCheckedWith cfg)) env st st' (.mk (.get x) ⟨#[1], loc⟩ hints) 1
    (by simp [holeEvents_eq, holeEvents.prefix, holeEvents.children, Instr.desc])
    (by rfl) (by rfl) (by rfl) (by rfl) hj (by rfl) (by rfl) (by rfl)
  exact ⟨_, hseq, rfl, rfl⟩

theorem elabFuncWithBody_i64_single_i64 (cfg : Config) (env : ModuleEnv) (lf : Loc)
    (i : Instr Loc) (j : TypedInstr) (s2 : State)
    (hseq : ((seqWith (elabWith cfg) [i] (some (⟨.i64, none⟩, elabCheckedWith cfg))).run env).run
      constI64ElabSeqState = .ok (([j], #[1], true), s2))
    (hj : j.info.cells = #[1]) (hs : s2.store = gConstI64Store)
    (hl : s2.labels = constI64ElabSeqState.labels) :
    ((elabFuncWithBody cfg [.i64] [i] lf none #[0]).run env).run constI64ElabSetupState =
      .ok ([j], { s2 with labels := [], locals := [] }) := by
  have hseq' : (seqWith (elabWith cfg) [i] (some (⟨.i64, none⟩, elabCheckedWith cfg))) env
      constI64ElabSeqState = .ok (([j], #[1], true), s2) := hseq
  have hcv := checkValues_i64_i64 cfg env lf { s2 with labels := [], locals := [] } hs
  have hcv' : (checkValues (mkHooks cfg) lf #[1] #[0]) env { s2 with labels := [], locals := [] } =
      .ok ((), { s2 with labels := [], locals := [] }) := hcv
  have hrt : retagLastBlock [j] #[1] s2.reachable #[0] = false := by
    simp [retagLastBlock, divergentInferredBlock, hj]
  have hres := resolveValType_i64 env lf constI64ElabSetupState
  unfold elabFuncWithBody
  simp only [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Functor.map, StateT.map,
    hres, Option.map_none, withLabel, mkHooks, hooksOf, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.bind, Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift]
  erw [hseq']
  simp only [hl, constI64ElabSeqState, ReaderT.pure, ReaderT.bind]
  simp only [mkHooks, hooksOf] at hcv'
  simp only [List.length_singleton]
  simp only [bind, StateT.bind, pure, StateT.pure, StateT.modifyGet, Except.pure, Except.bind,
    ↓reduceIte, hrt, Bool.false_eq_true, show (#[1] : Array Cell).size = 1 from rfl,
    beq_self_eq_true, ReaderT.bind]
  rw [hl]
  erw [hcv']
  rfl

theorem elabFuncWith_get_global (cfg : Config) (env : ModuleEnv) (lf : Loc) (x : Ident)
    (loc : Loc) (hints : Hints) (m : Bool) (hg : env.globals.lookup x.desc = some (m, .i64)) :
    Elab.run env (elabFuncWith cfg [] [.i64] [.mk (.get x) loc hints] lf none) =
      .ok ([.mk (.get x) ⟨#[1], loc⟩ hints], gConstI64Store) := by
  obtain ⟨s2, hseq, hs, hl⟩ := seq_single_get cfg x loc hints env m hg
  rw [elabFuncWith_i64_setup, elabFuncWithBody_i64_single_i64 cfg env lf _ _ s2 hseq rfl hs hl]
  simp [Except.map, hs]

theorem exports_runAt (name : String) (lv lsp : Loc) :
    exports name [exportRunAt lv lsp] = .ok ["run"] := by
  with_unfolding_all rfl

theorem compilationPriority_runAt (lv lsp : Loc) :
    compilationPriority [exportRunAt lv lsp] = none := by
  with_unfolding_all rfl

theorem lowerFuncWith_get (L : GC.LEnv) (T : Typing) (n ty : Ident) (lv lsp : Loc) (x : Ident)
    (a : Annot) (h : Hints) (hh : Hints.isEmpty h = true) :
    lowerFuncWith (lanesWith L) T n (some ty) (some ⟨[], [.i64]⟩) [.mk (.get x) a h]
        [exportRunAt lv lsp] none =
      .ok (.func (some n.desc) (some (index T.info.remap ty), some (funcType T.info.remap ⟨[], [.i64]⟩))
        [] [.globalGet (.id (T.info.remap x.desc))] ["run"] none) := by
  have hB := GetGlobal.lowerAt_get_global L T {} 99999 x a h hh rfl
  simp only [ReaderT.run, StateT.run] at hB
  unfold lowerFuncWith
  simp [lowerWith, show Lower.dispatchFuel = 99999 + 1 from rfl, List.mapM_cons, List.mapM_nil,
    ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
    StateT.pure, Except.pure, hB, exports_runAt, compilationPriority_runAt]

theorem startFields_runAt (name : String) (lv lsp : Loc) :
    startFields name [exportRunAt lv lsp] = [] := by
  with_unfolding_all rfl

theorem guardedExportFields_runAt (name : String) (lv lsp : Loc) :
    guardedExportFields .func name [exportRunAt lv lsp] = .ok [] := by
  with_unfolding_all rfl

theorem funcType_i64 (remap : String → String) :
    funcType remap ⟨[], [.i64]⟩ = ⟨#[], #[.i64]⟩ := by
  with_unfolding_all rfl

theorem funcStep (ls : ConstLocs) (gl : GReadLocs) (f : Located (ModuleField Loc))
    (hf : f.loc = ls.fnField) (st : FieldState) (C : FieldCtx) (L : GC.LEnv)
    (hL : C.lanes = lanesWith L) (hcf : C.opts.collectForms = false)
    (G : List (String × Bool × ValType)) (r : Loc → Bool → Option Nat)
    (store : Elab.Store) (x : Ident) (a : Annot) (h : Hints)
    (hel : Elab.run { st.env with globals := G }
      (Elab.elabFuncWith C.cfg [] [.i64] [gConstGetAt gl] ls.fnField none) =
      .ok ([.mk (.get x) a h], store))
    (hx : x.desc = "g_0") (hh : Hints.isEmpty h = true) :
    FuncOwner.funcStep f ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i64]⟩) none
        [gConstGetAt gl] [exportRunAt ls.attrVal ls.attrSpan] st C G r =
      .ok { st with
        out := st.out ++ [.func (some "f_0") (some (.id (C.info.remap "t_0")), some ⟨#[], #[.i64]⟩)
          [] [.globalGet (.id (C.info.remap "g_0"))] ["run"] none]
        prov := st.prov ++
          [.func C.run (stmtNodes r ([gConstGetAt gl].flatMap Conditions.instrItems))] } := by
  have hlow := lowerFuncWith_get L ⟨store, { C.info with sideRemap := fun _ _ => none }⟩
    ⟨"f_0", ls.fnId⟩ ⟨"t_0", ls.fnTy⟩ ls.attrVal ls.attrSpan x a h hh
  rw [hx] at hlow
  unfold FuncOwner.funcStep
  simp only [hf, hL] at *
  simp [funcSigOf, liftDiag, hel, hlow, bind, Except.bind, pure, Except.pure, Except.mapError,
    startFields_runAt, guardedExportFields_runAt, funcType_i64, index, hcf]

theorem funcStep_noOwner (ls : ConstLocs) (gl : GReadLocs)
    (st : FieldState) (C : FieldCtx) (L : GC.LEnv) (hL : C.lanes = lanesWith L)
    (hown : C.opts.owners = none) (hg : C.globalsOnly = false)
    (hcf : C.opts.collectForms = false) (m : Bool)
    (hglob : (st.env.globals ++
        C.allGlobals.filter (fun (g, _, _) => !(st.env.globals.any (·.1 == g)))).lookup "g_0" =
      some (m, .i64)) :
    lowerLocatedRec ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i64]⟩)
        (none, [gConstGetAt gl]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩ st C =
      .ok { st with
        out := st.out ++ [.func (some "f_0") (some (.id (C.info.remap "t_0")), some ⟨#[], #[.i64]⟩)
          [] [.globalGet (.id (C.info.remap "g_0"))] ["run"] none]
        prov := st.prov ++
          [.func C.run (stmtNodes (fun _ _ => none)
            ([gConstGetAt gl].flatMap Conditions.instrItems))] } := by
  rw [lowerLocatedRec, FuncOwner.lowerField_func_noOwner _ _ _ _ _ _ _ _ st C hown hg]
  exact funcStep ls gl _ rfl st C L hL hcf _ _ gConstI64Store ⟨"g_0", gl.getId⟩ ⟨#[1], gl.getE⟩ {}
    (elabFuncWith_get_global C.cfg _ ls.fnField ⟨"g_0", gl.getId⟩ gl.getE {} m hglob) rfl rfl

/-! ## 5. The two field passes and the module -/

theorem typeStep (ls : ConstLocs) (st : FieldState) (C : FieldCtx) :
    lowerLocatedRec ⟨.type_ [⟨(⟨"t_0", ls.tyId⟩,
        (⟨.func ⟨[], [.i64]⟩, none, true, none, none⟩ : SubType)), ls.tyEntry⟩], ls.tyField⟩ st C =
      .ok { st with out := st.out ++ [gConstI64TypesField], prov := st.prov ++ [.leaf C.run] } := by
  rw [lowerLocatedRec, lowerField]
  simp [recType, subType, bind, Except.bind, pure, Except.pure, gConstI64TypesField]
  with_unfolding_all rfl

theorem funcSkip (ls : ConstLocs) (gl : GReadLocs) (st : FieldState) (C : FieldCtx)
    (hg : C.globalsOnly = true) :
    lowerLocatedRec ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i64]⟩)
        (none, [gConstGetAt gl]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩ st C =
      .ok st := by
  rw [lowerLocatedRec, lowerField]
  simp [hg, bind, Except.bind, pure, Except.pure]

theorem fieldsRec_single (f : Located (ModuleField Loc)) (st : FieldState) (C : FieldCtx) :
    lowerFieldsRec [f] st C = lowerLocatedRec f st C := by
  simp only [lowerFieldsRec, bind, Except.bind]
  cases lowerLocatedRec f st C <;> rfl

theorem fieldsRec_cons_ok (f : Located (ModuleField Loc)) (fs : List (Located (ModuleField Loc)))
    (st st' : FieldState) (C : FieldCtx) (h : lowerLocatedRec f st C = .ok st') :
    lowerFieldsRec (f :: fs) st C = lowerFieldsRec fs st' C := by
  simp only [lowerFieldsRec, bind, Except.bind, h]

theorem prefixSteps (b : BitVec 64) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = configWith fr cd) (hforms : C.opts.collectForms = false)
    (rest : List (Located (ModuleField Loc))) :
    lowerFieldsRec ((gConstI64AstAt b ls gl).take 2 ++ rest) { env := E } C =
      lowerFieldsRec rest (gConstI64PrefixState b C E) C := by
  let st1 : FieldState := { env := E, out := [gConstI64TypesField], prov := [.leaf C.run] }
  have h1 : lowerLocatedRec ((gConstI64AstAt b ls gl)[0]'(by simp [gConstI64AstAt]))
      { env := E } C = .ok st1 :=
    typeStep ls _ C
  have h2 : lowerLocatedRec ((gConstI64AstAt b ls gl)[1]'(by simp [gConstI64AstAt])) st1 C =
      .ok (gConstI64PrefixState b C E) :=
    globalStep b ls gl st1 C fr cd hcfg hforms
  exact (fieldsRec_cons_ok _ _ _ _ C h1).trans (fieldsRec_cons_ok _ _ _ _ C h2)

theorem firstPass (b : BitVec 64) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = configWith fr cd) (hforms : C.opts.collectForms = false) :
    lowerFields { C with globalsOnly := true } (gConstI64AstAt b ls gl) { env := E } =
      .ok (gConstI64PrefixState b C E) := by
  have hp := prefixSteps b ls gl { C with globalsOnly := true } E fr cd hcfg hforms
    [(gConstI64AstAt b ls gl)[2]'(by simp [gConstI64AstAt])]
  exact hp.trans ((fieldsRec_single _ _ _).trans (funcSkip ls gl _ _ rfl))

theorem prefix_lookup (b : BitVec 64) (C : FieldCtx) (E : ModuleEnv)
    (hE : E.globals.lookup "g_0" = none) (later : List (String × Bool × ValType)) :
    ((gConstI64PrefixState b C E).env.globals ++ later).lookup "g_0" = some (false, .i64) := by
  simp [gConstI64PrefixState, List.lookup_append, hE]

theorem secondPass (b : BitVec 64) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (fr : List (String × String × Bool)) (cd : Bool) (L : GC.LEnv)
    (hcfg : C.cfg = configWith fr cd) (hL : C.lanes = lanesWith L)
    (hown : C.opts.owners = none) (hg : C.globalsOnly = false)
    (hforms : C.opts.collectForms = false) (hE : E.globals.lookup "g_0" = none) :
    lowerFields C (gConstI64AstAt b ls gl) { env := E } = .ok (gConstI64FieldsState b gl C E) := by
  have hp := prefixSteps b ls gl C E fr cd hcfg hforms
    [(gConstI64AstAt b ls gl)[2]'(by simp [gConstI64AstAt])]
  have hs : lowerFields C (gConstI64AstAt b ls gl) { env := E } =
      lowerLocatedRec ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i64]⟩)
        (none, [gConstGetAt gl]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩
        (gConstI64PrefixState b C E) C :=
    hp.trans (fieldsRec_single _ _ _)
  rw [hs, funcStep_noOwner ls gl _ C L hL hown hg hforms false (prefix_lookup b C E hE _)]
  rfl

section Module

variable (b : BitVec 64) (ls : ConstLocs) (gl : GReadLocs)

theorem checkTypeNames_g : Lower.Check.checkTypeNames (gConstI64AstAt b ls gl) = .ok () := by
  simp [Lower.Check.checkTypeNames, gConstI64AstAt, Lower.Check.reservedTypeNames]
  with_unfolding_all rfl
theorem checkModule_g : Lower.Check.checkModule (gConstI64AstAt b ls gl) = .ok () := by
  unfold Lower.Check.checkModule
  rw [checkTypeNames_g]
  with_unfolding_all rfl
theorem declares_g : Lower.declaresCustomDescriptors (gConstI64AstAt b ls gl) = false := by
  with_unfolding_all rfl
theorem uses_g : Lower.Check.usesCustomDescriptors (gConstI64AstAt b ls gl) = false := by
  with_unfolding_all rfl
theorem checkCompact_g (features : List (Silmaril.Wasm.Wax.Full.Feature × Bool)) :
    Lower.DeclaredFeatures.checkCompactImports (gConstI64AstAt b ls gl) features = .ok () := by
  with_unfolding_all rfl
theorem compactOn_g (c : Bool) :
    Lower.DeclaredFeatures.compactImportsOn (gConstI64AstAt b ls gl) c = c := by
  with_unfolding_all cases c <;> rfl
theorem checkFeatures_g (cliOff enabled : Bool) :
    Lower.Check.checkFeatures (gConstI64AstAt b ls gl)
      (Lower.declaresCustomDescriptors (gConstI64AstAt b ls gl)) cliOff enabled = .ok () := by
  simp [Lower.Check.checkFeatures, declares_g, uses_g]; rfl
theorem customOn_g (opts : Lower.ModuleOptions) :
    Lower.customDescriptorsOn (gConstI64AstAt b ls gl) opts =
      ((opts.features.reverse.find? (·.1 == .customDescriptors)).map (·.2)).getD false := by
  simp [Lower.customDescriptorsOn, declares_g]
theorem collectEnv_g :
    Lower.collectEnv (gConstI64AstAt b ls gl) = .ok (constI64EnvTypes, constI64Env) := by
  with_unfolding_all rfl
theorem expandSplices_g :
    Lower.expandSplices (gConstI64AstAt b ls gl) = .ok (gConstI64AstAt b ls gl) := by
  with_unfolding_all rfl
theorem flatten_g : Lower.flattenConditionals (gConstI64AstAt b ls gl) = gConstI64AstAt b ls gl := by
  with_unfolding_all rfl

theorem passes_g :
    Lower.lowerModuleAll (gConstI64AstAt b ls gl) {} = (do
      let pre ← Lower.lowerFields { gConstI64FieldCtxAt b ls gl with globalsOnly := true }
        (gConstI64AstAt b ls gl) { env := constI64Env }
      let st ← Lower.lowerFields
        { gConstI64FieldCtxAt b ls gl with
            allDefined := pre.defined, allGlobals := pre.env.globals }
        (gConstI64AstAt b ls gl) { env := constI64Env }
      postPassOf (gConstI64FieldCtxAt b ls gl).info.remap st) := by
  unfold Lower.lowerModuleAll
  have hf := fun c e => checkFeatures_g b ls gl c e
  rw [declares_g] at hf
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  simp only [expandSplices_g, hb, checkModule_g, flatten_g,
    collectEnv_g, declares_g, checkCompact_g, compactOn_g, customOn_g, hf, pure_bind]
  with_unfolding_all rfl

theorem instrItems_get : [gConstGetAt gl].flatMap Conditions.instrItems = [] := by
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
    (by simp [Conditions.instrChildren])
theorem remap_t0 : (gConstI64FieldCtxAt b ls gl).info.remap "t_0" = "t_0" := by
  simp [gConstI64FieldCtxAt, Lower.Reuse.remap]
theorem remap_g0 : (gConstI64FieldCtxAt b ls gl).info.remap "g_0" = "g_0" := by
  simp [gConstI64FieldCtxAt, Lower.Reuse.remap]
theorem refs_types : Lower.fieldTypeRefs gConstI64TypesField = [] := by with_unfolding_all rfl
theorem refs_global (s : String) :
    Lower.fieldTypeRefs (.global (some "g_0") ⟨false, .i64⟩ [.const (.i64 s)] []) = [] := by
  with_unfolding_all rfl
theorem refs_func : Lower.fieldTypeRefs (gConstI64FuncField id) = ["t_0"] := by
  with_unfolding_all rfl
theorem instrs_types : Lower.fieldInstrs gConstI64TypesField = [] := by with_unfolding_all rfl
theorem instrs_global (s : String) :
    Lower.fieldInstrs (.global (some "g_0") ⟨false, .i64⟩ [.const (.i64 s)] []) =
      [.const (.i64 s)] := by
  with_unfolding_all rfl
theorem instrs_func : Lower.fieldInstrs (gConstI64FuncField id) = [.globalGet (.id "g_0")] := by
  with_unfolding_all rfl
theorem typeRefs_const (s : String) : Lower.typeRefs (.const (.i64 s)) = [] := by
  with_unfolding_all rfl
theorem typeRefs_get : Lower.typeRefs (.globalGet (.id "g_0")) = [] := by with_unfolding_all rfl
theorem foldOrder_nil : Lower.HashOrder.foldOrder ([] : List String) = [] := by
  with_unfolding_all rfl
theorem sentinel_g (s : String) :
    ((gConstI64Out s).flatMap fun f =>
        Lower.fieldTypeRefs f ++ (Lower.fieldInstrs f).flatMap Lower.typeRefs).find?
      (·.startsWith "<rec-reuse:") = none := by
  simp [gConstI64Out, refs_types, refs_global, refs_func, instrs_types, instrs_global,
    instrs_func, typeRefs_const, typeRefs_get]
theorem refFuncs_get :
    Lower.refFuncs (Target.preorderList
      [Target.Instr.globalGet (.id "g_0") (R := Target.Spelling.text)]) = [] := by
  with_unfolding_all rfl
theorem refFuncs_const (s : String) :
    Lower.refFuncs [Target.Instr.const (.i64 s) (R := Target.Spelling.text)] = [] := by
  with_unfolding_all rfl
theorem synth_g (s : String) (r : String → String) :
    Lower.synthesizedFields r [] (gConstI64Out s) = [] := by
  simp [Lower.synthesizedFields, gConstI64Out, refs_types, refs_global, refs_func, instrs_types,
    instrs_global, instrs_func, typeRefs_const, typeRefs_get, foldOrder_nil]
  simp [gConstI64TypesField, gConstI64FuncField, refFuncs_get, refFuncs_const, foldOrder_nil]
theorem reorder_g (s : String) : Lower.reorderGuarded (gConstI64Out s) = gConstI64Out s := by
  with_unfolding_all rfl
theorem reorderNeeded_g (s : String) : Lower.reorderGuardedNeeded (gConstI64Out s) = false := by
  with_unfolding_all rfl
theorem funcField_id :
    gConstI64FuncField (gConstI64FieldCtxAt b ls gl).info.remap = gConstI64FuncField id := by
  simp only [gConstI64FuncField, remap_t0, remap_g0, id]

theorem postPass_g (C : FieldCtx) (hC : C.info.remap = (gConstI64FieldCtxAt b ls gl).info.remap)
    (hrun : C.run = 0) :
    postPassOf (gConstI64FieldCtxAt b ls gl).info.remap (gConstI64FieldsState b gl C constI64Env) =
      .ok (gConstI64Lowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  have hout : (gConstI64FieldsState b gl C constI64Env).out =
      gConstI64Out (Decompile.Literal.intSpelling b) := by
    simp only [gConstI64FieldsState, gConstI64PrefixState, hC, funcField_id, gConstI64Out,
      List.cons_append, List.nil_append]
  unfold postPassOf
  simp only [hout, sentinel_g, Bool.not_false, synth_g, List.append_nil, reorder_g,
    reorderNeeded_g, List.map_nil]
  simp only [gConstI64FieldsState, gConstI64PrefixState, instrItems_get gl, hrun]
  simp [gConstI64Out, gConstI64Lowered, gConstI64TypesField, gConstI64FuncField, pure, Except.pure]

theorem lowerModuleAll_g :
    Lower.lowerModuleAll (gConstI64AstAt b ls gl) {} =
      .ok (gConstI64Lowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  rw [passes_g, firstPass b ls gl (gConstI64FieldCtxAt b ls gl) constI64Env _ false rfl rfl]
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  rw [hb, secondPass b ls gl _ constI64Env _ false _ rfl rfl rfl rfl rfl rfl, hb]
  exact postPass_g b ls gl _ rfl rfl

theorem lowerModule_g :
    Lower.lowerModule (gConstI64AstAt b ls gl) =
      .ok (gConstI64Lowered (Decompile.Literal.intSpelling b)) := by
  unfold Lower.lowerModule Lower.lowerModuleProv
  rw [lowerModuleAll_g]
  rfl

end Module

/-! ## 6. Resolve and the Core projection -/

theorem resolveToCore_gConstI64Lowered (s : String) (v : Nat)
    (h : Resolve.intBits 64 s = .ok v) :
    resolveToCore (gConstI64Lowered s) = .ok (gConstI64 v.toUInt64.toBitVec) := by
  have hc : Resolve.const (.i64 s) = .ok (.i64 v.toUInt64) := by
    simp [Resolve.const, h, bind, Except.bind, pure, Except.pure]
  have hp : ∀ env ls,
      Resolve.plain env ls (.const (.i64 s)) = .ok (.const (.i64 v.toUInt64)) := by
    intro env ls; simp only [Resolve.plain, hc]; rfl
  have hi : ∀ env ls,
      Resolve.instrs env ls [.const (.i64 s)] = pure [.const (.i64 v.toUInt64)] := by
    intro env ls; simp only [Resolve.instrs, Resolve.instr, hp]; rfl
  have hce : ∀ env, Resolve.constExpr env [.const (.i64 s)] = pure [.const (.i64 v.toUInt64)] := by
    intro env; simp only [Resolve.constExpr, hi]; rfl
  have he : SugarExpand.expandChecked (gConstI64Lowered s) = .ok (gConstI64Lowered s) := by
    with_unfolding_all rfl
  have hprep : Resolve.prepared {} (gConstI64Lowered s) = gConstI64Lowered s := by
    with_unfolding_all rfl
  unfold resolveToCore Resolve.module_
  simp only [he, hprep, bind, Except.bind]
  simp only [gConstI64Lowered, List.filterMap, List.zipIdx, List.forIn_cons, List.forIn_nil,
    List.mapM_cons, List.mapM_nil, hce]
  with_unfolding_all rfl

theorem resolveToCore_intSpelling (b : BitVec 64) :
    resolveToCore (gConstI64Lowered (Decompile.Literal.intSpelling b)) = .ok (gConstI64 b) := by
  rw [resolveToCore_gConstI64Lowered _ _ (Decompile.Literal.intBits_intSpelling (by decide) b),
    toUInt64_toNat_toBitVec]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Lower
