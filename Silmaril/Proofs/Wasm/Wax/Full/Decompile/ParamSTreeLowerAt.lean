module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeTypedLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: the located production driver for `STree`

See `Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowerAt.Thms` for the statements.
* `elabFuncWith_sTree`: production `elabFuncWith` on the one-statement body, following
  `BTreeElabFunc` (setup of the parameters and the result cell, then the body's `seqWith` via
  #9784's `seqWith_sTree`, no retag, `checkValues` against the result cell). The helpers
  `resolveValType_int`, `localName_zero`/`_one`, `append_filter_self` and `checkValues_one` exist
  only in `BTreeElabFunc`'s proof module, so they are restated here.
* `lowerModule_sTree`: the located shell (`sameUpToLoc_boundModuleAst_iff`), elaboration, the
  bridge (`STree.lowTyped_typedAt`, `STree.noHints_of_reloc`), #9778's entry lowering
  `mapM_lowerWith_sTree_entry`, and the located driver `lowerModule_boundModuleAstAt_of`. Its
  post-pass conditions hold because `stTcode` has no type references and no `ref.func`
  (`mem_preorder_st`). `out_one` is restated from I4's proof module. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowerAt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## Function-level elaboration -/

theorem resolveValType_i32 (loc : Loc) (env : ModuleEnv) (s : State) :
    ((resolveValType loc (Convert.numType (.int .i32))).run env).run s =
      .ok (⟨Convert.numType (.int .i32), none⟩, s) := by
  simp [resolveValType, resolveValType.go, Convert.numType, read, readThe, MonadReaderOf.read,
    MonadReader.read, ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run]

theorem localName_zero : Convert.localName 0 = "x_0" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem localName_one : Convert.localName 1 = "x_1" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

theorem checkValues_one (h : Hooks) (loc : Loc) (v r : Cell) (env : ModuleEnv) (s : State)
    (hr : s.store.get r = .valtype ⟨Convert.numType (.int .i32), none⟩)
    (hv : s.store.get v = .valtype ⟨Convert.numType (.int .i32), none⟩) :
    ((checkValues h loc #[v] #[r]).run env).run s = .ok ((), s) := by
  simp [checkValues, checkWith, check, getT, hr, hv, forIn, ForIn.forIn, Convert.numType,
    bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, ReaderT.run, StateT.run, ValType.same]

theorem elabFuncWithBody_sTree (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : STree.Shaped e i) (hd : e.elabDepth ≤ 99999) (loc : Loc)
    (r : Cell) (s : State) (hs : LocalsTyped s ⟨Convert.numType (.int .i32), none⟩)
    (hds : StoreDesc s.store) (hr : s.store.get r = .valtype ⟨Convert.numType (.int .i32), none⟩) :
    ∃ s', ((elabFuncWithBody (configWith fr cd) [Convert.numType (.int .i32)] [i] loc none
        #[r]).run env).run s =
      .ok ([e.typedAt i s.store.nodes.size], s') ∧
      s'.store.nodes.size = s.store.nodes.size + e.cells ∧
      StoreInv s'.store s.store.nodes.size ⟨Convert.numType (.int .i32), none⟩ ∧
      ∀ j, j < s.store.nodes.size → s'.store.nodes[j]? = s.store.nodes[j]? := by
  let L : LabelInfo := ⟨none, some #[r], [], false⟩
  have hsL : LocalsTyped { s with labels := L :: s.labels } ⟨Convert.numType (.int .i32), none⟩ :=
    fun k => hs k
  obtain ⟨st', hseq, hsz, hinv, hag⟩ := seqWith_sTree fr cd env hsh 99999 hd
    { s with labels := L :: s.labels } hsL hds
  have hW : elabWith (configWith fr cd) = elabAt (configWith fr cd) (99999 + 1) := rfl
  have hC : elabCheckedWith (configWith fr cd) = elabCheckedAt (configWith fr cd) (99999 + 1) :=
    rfl
  rw [← hW, ← hC] at hseq
  simp only at hsz hinv hag
  simp only [elabFuncWithBody, withLabel, mkHooks, hooksOf]
  simp only [ReaderT.run, StateT.run] at hseq
  have hres := resolveValType_i32 loc env s
  simp only [ReaderT.run, StateT.run] at hres
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, Functor.map, StateT.map,
    hres, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, pure, Except.pure, Option.map, ReaderT.run,
    StateT.run]
  rw [hseq]
  have hret : ∀ b,
      retagLastBlock [e.typedAt i s.store.nodes.size] #[e.cell s.store.nodes.size] b #[r]
      = false := by
    intro b; simp [retagLastBlock, divergentInferredBlock, STree.typedAt_cells hsh]
  have hrlt := lt_size_of_get s.store r _ hr
  have hr' : st'.get r = .valtype ⟨Convert.numType (.int .i32), none⟩ := by
    rw [← get_prefix s.store st' hds r hrlt
      (Nat.lt_of_lt_of_le hrlt (by omega)) (fun i hi => (hag i (Nat.lt_of_le_of_lt hi hrlt)).symm)]
    exact hr
  have hv := STree.get_cell e st' s.store.nodes.size _ hinv hsz
  simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, StateT.modifyGet,
    List.tail_cons, ReaderT.pure, ReaderT.bind, hret, Bool.false_eq_true, ↓reduceIte,
    Array.size_singleton, List.length_singleton, beq_self_eq_true]
  have hcv := checkValues_one (hooksOf (configWith fr cd) (elabWith (configWith fr cd))
    (elabCheckedWith (configWith fr cd))) loc (e.cell s.store.nodes.size) r env
    { s with store := st', labels := s.labels, seqUninit := s.uninit, reachable := true,
             blockArgs := #[] }
    hr' hv
  simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hcv
  rw [hcv]
  exact ⟨_, rfl, hsz, hinv, hag⟩

theorem elabFuncWith_sTree (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv)
    {e : STree} {i : Instr Loc} (hsh : STree.Shaped e i) (hd : e.elabDepth ≤ 99999) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int .i32)), (some x1, Convert.numType (.int .i32))]
        [Convert.numType (.int .i32)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.cells ∧ StoreInv st 3 ⟨Convert.numType (.int .i32), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int .i32), none⟩)) := by
  have hres := fun l s => resolveValType_i32 l fenv s
  simp only [ReaderT.run, StateT.run] at hres
  simp only [Elab.run, elabFuncWith, withScope, List.forIn_cons, List.forIn_nil, List.mapM_cons,
    List.mapM_nil, bind, ReaderT.bind, StateT.bind, Except.bind, hres, fresh, bindLocal, get,
    getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, pure,
    ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run, Store.make]
  simp only [Array.size_push, Array.size_empty, Nat.zero_add, Nat.reduceAdd]
  let v : InferredType := .valtype ⟨Convert.numType (.int .i32), none⟩
  let S0 : State :=
    { store := { nodes := ((#[].push (Node.root v)).push (Node.root v)).push (Node.root v) },
      locals := [(x1.desc,
                    { cell := 1, decl := x1.loc }),
                 (x0.desc,
                    { cell := 0, decl := x0.loc })],
      returns := #[2] }
  have hget : ∀ i : Nat, i < 3 → S0.store.get i = v := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  have hS : LocalsTyped S0 ⟨Convert.numType (.int .i32), none⟩ := by
    intro k
    rcases k with ⟨_ | _ | k, hk⟩
    · exact ⟨⟨0, x0.loc⟩,
        by simp [S0, hx0, hx1, localName_zero, localName_one]; rfl,
        hget 0 (by decide), by simp [S0]⟩
    · exact ⟨⟨1, x1.loc⟩,
        by simp [S0, hx0, hx1, localName_zero, localName_one],
        hget 1 (by decide), by simp [S0]⟩
    · omega
  have hD : StoreDesc S0.store := by
    intro c d h
    have hc := lt_of_getElem?_some h
    simp only [S0, Array.size_push, Array.size_empty] at hc
    rcases c with _ | _ | _ | c
    · simp [S0] at h
    · simp [S0] at h
    · simp [S0] at h
    · exact absurd hc (Nat.not_lt.mpr (Nat.le_add_left 3 c))
  obtain ⟨s', hbody, hsz, hinv, hag⟩ :=
    elabFuncWithBody_sTree fr cd fenv hsh hd loc 2 S0 hS hD (hget 2 (by decide))
  simp only [ReaderT.run, StateT.run] at hbody
  have h3 : S0.store.nodes.size = 3 := rfl
  rw [hbody]
  refine ⟨_, rfl, by rw [hsz, h3], h3 ▸ hinv, fun j hj => ?_⟩
  rw [hag j (by rw [h3]; exact hj)]
  rcases j with _ | _ | _ | j
  · rfl
  · rfl
  · rfl
  · exact absurd hj (Nat.not_lt.mpr (Nat.le_add_left 3 j))

/-! ## The located shell -/

theorem located_of_sameUpToLoc (e : STree) (p : Module Loc)
    (h : SameUpToLoc p (boundModuleAst .i32 [e.wax])) :
    ∃ ls i, p = boundModuleAstAt .i32 ls [i] ∧ relocInstr ⟨0, 0⟩ i = relocInstr ⟨0, 0⟩ e.wax := by
  obtain ⟨ls, bs, rfl, hbs⟩ := (sameUpToLoc_boundModuleAst_iff .i32 _ p).mp h
  rcases bs with _ | ⟨i, _ | ⟨_, _⟩⟩ <;> simp [relocInstrs] at hbs
  exact ⟨ls, i, rfl, hbs⟩

/-! ## Post-pass facts of `stTcode` -/

theorem preorder_append {R : Target.Spelling} : ∀ a b : List (Target.Instr R),
    Target.preorderList (a ++ b) = Target.preorderList a ++ Target.preorderList b
  | [], b => rfl
  | i :: a, b => by simp [Target.preorderList, preorder_append a b]

/-- Every pre-order instruction of `stTcode e` is a `local.get`, an operator, or an unlabelled
`i32` block or `if`. -/
theorem mem_preorder_st : ∀ (e : STree), ∀ i ∈ Target.preorderList (stTcode e),
    (∃ x, i = .localGet x) ∨ (∃ op, i = .binOp op) ∨
      (∃ b, i = .block none (some (.valType (tval .i32))) b) ∨
      (∃ th el, i = .if none (some (.valType (tval .i32))) th el)
  | .local k, i, h => by
    simp [stTcode, Target.preorderList, Target.Instr.preorder] at h; exact Or.inl ⟨_, h⟩
  | .bin o a b, i, h => by
    simp only [stTcode, preorder_append, List.mem_append] at h
    rcases h with (h | h) | h
    · exact mem_preorder_st a i h
    · exact mem_preorder_st b i h
    · simp [Target.preorderList, Target.Instr.preorder] at h; exact Or.inr (Or.inl ⟨_, h⟩)
  | .blk e, i, h => by
    simp only [stTcode, Target.preorderList, Target.Instr.preorder, List.append_nil,
      List.mem_cons] at h
    rcases h with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨_, h⟩))
    · exact mem_preorder_st e i h
  | .ite c a b, i, h => by
    simp only [stTcode, preorder_append, List.mem_append, Target.preorderList,
      Target.Instr.preorder, List.append_nil, List.mem_cons] at h
    rcases h with h | h | h | h
    · exact mem_preorder_st c i h
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, h⟩))
    · exact mem_preorder_st a i h
    · exact mem_preorder_st b i h

theorem hrefs_st (e : STree) :
    ∀ i ∈ Target.preorderList (stTcode e), Lower.typeRefs i = [] := by
  intro i hi
  rcases mem_preorder_st e i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨bb, rfl⟩ | ⟨th, el, rfl⟩ <;> rfl

theorem hfun_st (e : STree) : Lower.refFuncs (Target.preorderList (stTcode e)) = [] := by
  unfold Lower.refFuncs
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  rcases mem_preorder_st e i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨bb, rfl⟩ | ⟨th, el, rfl⟩ <;> rfl

theorem out_one (ws : List (Instr Loc)) (code : List Target.TInstr) :
    ({ name := none, fields := [boundTypesField .i32 (boundFieldCtx .i32 ws).info.remap,
        boundFuncOut .i32 (boundFieldCtx .i32 ws).info.remap [] code] } : Target.Text.Module) =
      oneFuncLowered .i32 code := by
  have hid : (boundFieldCtx .i32 ws).info.remap = id := funext (remap_bound .i32 ws)
  rw [hid]
  simp [boundTypesField, boundFuncOut, oneFuncLowered, typesField, funcTypeUse, Lower.recType,
    Lower.index, Lower.funcType, treeSign, boundTypeT0, Convert.L, Located.noLoc, Convert.ident,
    funcName_zero, typeName_zero, Lower.subType, Lower.valType, Convert.numType, tval]
  rfl

/-! ## The driver -/

theorem depth_le_elabDepth : ∀ e : STree, e.depth ≤ e.elabDepth := by
  intro e; induction e <;> simp only [STree.depth, STree.elabDepth] <;> omega

theorem lowerModule_sTree (e : STree) (hd : e.elabDepth + 2 ≤ Lower.dispatchFuel)
    (p : Module Loc) (hp : SameUpToLoc p (boundModuleAst .i32 [e.wax])) :
    Lower.lowerModule p = .ok (oneFuncLowered .i32 (stTcode e)) := by
  have hde : e.elabDepth ≤ 99999 := by unfold Lower.dispatchFuel at hd; omega
  have hdl : e.depth + 2 ≤ Lower.dispatchFuel := Nat.le_trans (by
    have := depth_le_elabDepth e; omega) hd
  obtain ⟨ls, i, rfl, hi⟩ := located_of_sameUpToLoc e p hp
  have hsh := STree.shaped_of_reloc ⟨0, 0⟩ e i hi
  obtain ⟨st, hrun, hsz, hinv, -⟩ :=
    elabFuncWith_sTree (Lower.funcRefsOf (boundModuleAstAt .i32 ls [i]) false) false
      { boundEnvAt .i32 ls with globals := [] } hsh hde ls.fnField
      ⟨Convert.localName 0, ls.x0⟩ ⟨Convert.localName 1, ls.x1⟩ rfl rfl
  have hty := STree.lowTyped_typedAt
    ⟨st, { (boundFieldCtxAt .i32 ls [i]).info with sideRemap := fun _ _ => none }⟩ 3 hinv hsh
    (STree.noHints_of_reloc ⟨0, 0⟩ hsh hi) 3 (Nat.le_refl _) (by simp only [hsz]; omega)
  have hlow := mapM_lowerWith_sTree_entry (boundL .i32) _ hty hdl
  have hcode : (([e.typedAt i 3].mapM
      (Lower.lowerWith (boundFieldCtxAt .i32 ls [i]).lanes)).run
      ⟨st, { (boundFieldCtxAt .i32 ls [i]).info with
        sideRemap := fun _ _ => none }⟩).run (Fragment.lowerEntry none (treeSign .i32).params) =
      .ok ([stTcode e], Fragment.lowerEntry none (treeSign .i32).params) := by
    rw [lanes_boundFieldCtxAt]; exact hlow
  have ha0 : (Fragment.lowerEntry none (treeSign .i32).params).allocated = [] := rfl
  have h := lowerModule_boundModuleAstAt_of .i32 ls [i] _ st [stTcode e]
    (Fragment.lowerEntry none (treeSign .i32).params) hrun hcode
    (by simpa using hrefs_st e) (by rw [ha0]; simp) (by simpa using hfun_st e)
  rw [h, remap_boundFieldCtxAt .i32 ls _ [e.wax], ha0]
  simpa using out_one [e.wax] (stTcode e)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowerAt
