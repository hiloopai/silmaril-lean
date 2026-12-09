module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowerBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: `Task.lowerBT` from the located driver

* `preorder_bt`, `hrefs_bt`, `hfun_bt`: the code `btTcode t e` (`local.get`, `binOp`, unlabelled
  value-typed `block`) has no type references and no `ref.func`, at any pre-order position.
* `out_bt`: under the identity `remap` (`remap_bound`), the driver's output with body
  `btTcode t e` and no locals is `btLowered t e`.
* `lowerBT_of`: every module `SameUpToLoc` `bAst t e` is the located shell around a relocated
  body (`sameUpToLoc_boundModuleAst_iff`). There:
  * `elabFuncWith_bTree_lowTyped` (#9459) gives production elaboration at the located
    signature, together with `LowTyped`;
  * `lowerWith_bTree` (#9455) lowers the typed body to `btTcode t e` from the canonical entry
    bindings (`lowerEntry_treeSign_lookup`);
  * the located driver `lowerModule_boundModuleAstAt_of` lowers the module. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeLowerAtP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem preorder_append {R : Target.Spelling} : ∀ a b : List (Target.Instr R),
    Target.preorderList (a ++ b) = Target.preorderList a ++ Target.preorderList b
  | [], b => rfl
  | i :: a, b => by simp [Target.preorderList, preorder_append a b]

/-- Every pre-order instruction of the code is a `local.get`, an operator, or an unlabelled
value-typed block. -/
theorem mem_preorder_bt (t : Silmaril.Wasm.IntType) : ∀ (e : BTree),
    ∀ i ∈ Target.preorderList (btTcode t e),
      (∃ x, i = .localGet x) ∨ (∃ op, i = .binOp op) ∨
        (∃ b, i = .block none (some (.valType (tval t))) b)
  | .local k, i, h => by
    simp [btTcode, Target.preorderList, Target.Instr.preorder] at h; exact Or.inl ⟨_, h⟩
  | .bin o a b, i, h => by
    simp only [btTcode, preorder_append,
      List.mem_append] at h
    rcases h with (h | h) | h
    · exact mem_preorder_bt t a i h
    · exact mem_preorder_bt t b i h
    · simp [Target.preorderList, Target.Instr.preorder] at h; exact Or.inr (Or.inl ⟨_, h⟩)
  | .blk e, i, h => by
    simp only [btTcode, Target.preorderList, Target.Instr.preorder, List.append_nil,
      List.mem_cons] at h
    rcases h with h | h
    · exact Or.inr (Or.inr ⟨_, h⟩)
    · exact mem_preorder_bt t e i h

theorem hrefs_bt (t : Silmaril.Wasm.IntType) (e : BTree) :
    ∀ i ∈ Target.preorderList (btTcode t e), Lower.typeRefs i = [] := by
  intro i hi
  rcases mem_preorder_bt t e i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨b, rfl⟩
  · rfl
  · rfl
  · cases t <;> rfl

theorem hfun_bt (t : Silmaril.Wasm.IntType) (e : BTree) :
    Lower.refFuncs (Target.preorderList (btTcode t e)) = [] := by
  unfold Lower.refFuncs
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  rcases mem_preorder_bt t e i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨b, rfl⟩ <;> rfl

theorem out_bt (t : Silmaril.Wasm.IntType) (e : BTree) :
    ({ name := none, fields := [boundTypesField t (boundFieldCtx t [e.wax t]).info.remap,
        boundFuncOut t (boundFieldCtx t [e.wax t]).info.remap [] (btTcode t e)] } :
      Target.Text.Module) = btLowered t e := by
  have hid : (boundFieldCtx t [e.wax t]).info.remap = id := funext (remap_bound t [e.wax t])
  rw [hid]
  cases t <;> simp [boundTypesField, boundFuncOut, btLowered, Lower.recType, Lower.index,
    Lower.funcType, treeSign, boundTypeT0, Convert.L, Located.noLoc, Convert.ident, funcName_zero,
    typeName_zero, Lower.subType, Lower.valType, Convert.numType, tval] <;> rfl

/-- **The lowering premise of the block subprofile**, under the shared bound. -/
theorem lowerBT_of (t : Silmaril.Wasm.IntType) (e : BTree) (hr : e.NoRot = true)
    (hd : e.depth + 2 ≤ Lower.dispatchFuel) : Task.lowerBT t e := by
  have hd' : e.depth ≤ 99999 := by unfold Lower.dispatchFuel at hd; omega
  intro p hp
  rw [ast_b] at hp
  obtain ⟨ls, bs, rfl, hbs⟩ := (sameUpToLoc_boundModuleAst_iff t [e.wax t] p).mp hp
  rcases bs with _ | ⟨ib, _ | _⟩ <;> simp [relocInstrs] at hbs
  obtain ⟨st, hrun, -, -, -, hty⟩ := elabFuncWith_bTree_lowTyped
    (Lower.funcRefsOf (boundModuleAstAt t ls [ib]) false) false
    { boundEnvAt t ls with globals := [] } t e hr hd' ls.fnField ⟨0, 0⟩ ib hbs
    ⟨Convert.localName 0, ls.x0⟩ ⟨Convert.localName 1, ls.x1⟩ rfl rfl
  have hlow := lowerWith_bTree (boundL t)
    ⟨st, { (boundFieldCtxAt t ls [ib]).info with sideRemap := fun _ _ => none }⟩
    (hty _) hd (Fragment.lowerEntry none (treeSign t).params) (lowerEntry_treeSign_lookup t)
  have hcode : (([e.typedAt ib 3].mapM (Lower.lowerWith (boundFieldCtxAt t ls [ib]).lanes)).run
      ⟨st, { (boundFieldCtxAt t ls [ib]).info with sideRemap := fun _ _ => none }⟩).run
      (Fragment.lowerEntry none (treeSign t).params) =
      .ok ([btTcode t e], Fragment.lowerEntry none (treeSign t).params) := by
    rw [lanes_boundFieldCtxAt]
    simp only [ReaderT.run, StateT.run] at hlow
    simp [List.mapM_cons, List.mapM_nil, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
      Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, hlow]
  have h := lowerModule_boundModuleAstAt_of t ls [ib] _ st [btTcode t e]
    (Fragment.lowerEntry none (treeSign t).params) hrun hcode
    (by simpa using hrefs_bt t e)
    (by have ha : (Fragment.lowerEntry none (treeSign t).params).allocated = [] := by
          cases t <;> rfl
        rw [ha]; simp)
    (by simpa using hfun_bt t e)
  rw [h, remap_boundFieldCtxAt t ls [ib] [e.wax t]]
  have ha : (Fragment.lowerEntry none (treeSign t).params).allocated = [] := by cases t <;> rfl
  rw [ha]
  simpa using out_bt t e

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BTreeLowerAtP
