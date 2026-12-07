module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerI64Out.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPostFunc.Thms

@[expose] public section

/-! # Proofs: the `i64` template after elaboration -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LowerI64Out

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The typing the driver hands to `lowerFuncWith` for the store `store`. -/
abbrev typingI64 (b : BitVec 64) (store : Elab.Store) : Typing :=
  ⟨store, { remap := (constI64FieldCtx b).info.remap,
            structFields := (constI64FieldCtx b).info.structFields }⟩

theorem mapM_singleton_run (lanes : List Lower.LowerLane) (t : Typing) (st : Lower.LState)
    (i : TypedInstr) (c : List Target.TInstr)
    (hi : ((Lower.lowerWith lanes i).run t).run st = .ok (c, st)) :
    (([i].mapM (Lower.lowerWith lanes)).run t).run st = .ok ([c], st) := by
  simp only [List.mapM_cons, List.mapM_nil]
  simp only [ReaderT.run, bind, ReaderT.bind, StateT.bind, StateT.run] at hi ⊢
  simp [hi, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind]

theorem lowerFuncWith_i64 (b : BitVec 64) (lfi lft lv lsp : Loc) (store : Elab.Store)
    (op : Located UnOp) (a ai ac : Annot) (h hi hc : Hints) (hop : op.desc = .neg)
    (hh : Lower.Hints.isEmpty h = true) (hhc : Lower.Hints.isEmpty hc = true)
    (hT : (typingI64 b store).valType? (typedI64Leaf b a ai h hi) = some .i64) :
    Lower.lowerFuncWith (constI64FieldCtx b).lanes (typingI64 b store) ⟨"f_0", lfi⟩
      (some ⟨"t_0", lft⟩) (some ⟨[], [.i64]⟩) [typedI64Lit b op a ai ac h hi hc]
      [exportRunAt lv lsp] none = .ok (constI64FuncField (Literal.intSpelling b)) := by
  have hB := mapM_singleton_run _ _ { retLabel := none, labels := [] } _ _
    (lowerWith_typedI64Lit (constI64FieldCtx b).lanes (typingI64 b store) _ b op a ai ac h hi hc
      hop hh hhc hT)
  have e1 : Lower.index (constI64FieldCtx b).info.remap ⟨"t_0", lft⟩ = .id "t_0" := by
    simp [Lower.index, constI64FieldCtx, constI64FieldCtxAt, Lower.Reuse.remap]
  have e2 : Lower.funcType (constI64FieldCtx b).info.remap ⟨[], [.i64]⟩ = ⟨#[], #[.i64]⟩ := by
    with_unfolding_all rfl
  have e3 : Lower.exports "f_0" [exportRunAt lv lsp] = .ok ["run"] := by with_unfolding_all rfl
  have e4 : Lower.compilationPriority [exportRunAt lv lsp] = none := by with_unfolding_all rfl
  unfold Lower.lowerFuncWith
  simp only [bind, Except.bind]
  simp only [Option.map_some, Option.getD_some, Option.map_none, List.foldl_nil, Option.toList]
  erw [hB]
  simp only [e1, e2, e3, e4]
  rfl

private theorem refs_types (b : BitVec 64) :
    Lower.fieldTypeRefs (constI64TypesField (constI64FieldCtx b).info.remap) = [] := by
  with_unfolding_all rfl
private theorem refs_func (s : String) : Lower.fieldTypeRefs (constI64FuncField s) = ["t_0"] := by
  with_unfolding_all rfl
private theorem instrs_types (b : BitVec 64) :
    Lower.fieldInstrs (constI64TypesField (constI64FieldCtx b).info.remap) = [] := by
  with_unfolding_all rfl
private theorem instrs_func (s : String) :
    Lower.fieldInstrs (constI64FuncField s) = [.const (.i64 s)] := by
  with_unfolding_all rfl
private theorem typeRefs_const (s : String) : Lower.typeRefs (.const (.i64 s)) = [] := by
  with_unfolding_all rfl
private theorem refFuncs_const (s : String) :
    Lower.refFuncs (Target.preorderList [Target.Instr.const (.i64 s) (R := Target.Spelling.text)]) =
      [] := by
  with_unfolding_all rfl
private theorem foldOrder_nil : Lower.HashOrder.foldOrder ([] : List String) = [] := by
  with_unfolding_all rfl

theorem synthesizedFields_i64 (b : BitVec 64) (s : String) :
    Lower.synthesizedFields (constI64FieldCtx b).info.remap []
      [constI64TypesField (constI64FieldCtx b).info.remap, constI64FuncField s] = [] := by
  simp [Lower.synthesizedFields, refs_types, refs_func, instrs_types, instrs_func, typeRefs_const,
    foldOrder_nil]
  simp [constI64TypesField, constI64FuncField, refFuncs_const, foldOrder_nil]

private theorem isModuleIf_func (s : String) : isModuleIf (constI64FuncField s) = false := rfl

theorem postPass_i64 (b : BitVec 64) (s : String) :
    postPassOf (constI64FieldCtx b).info.remap
      { env := constI64Env,
        out := [constI64TypesField (constI64FieldCtx b).info.remap, constI64FuncField s],
        prov := [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])],
        provComplete := !([constI64FuncField s].any isModuleIf) } =
      .ok ({ name := none,
             fields := [constI64TypesField (constI64FieldCtx b).info.remap, constI64FuncField s] },
           [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  have hno : ∀ f ∈ [constI64TypesField (constI64FieldCtx b).info.remap, constI64FuncField s],
      NoImportIf f := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact ⟨rfl, rfl⟩
  unfold postPassOf
  simp only [synthesizedFields_i64, List.append_nil, Bool.not_false]
  rw [reorderGuarded_of_noImportIf _ hno, reorderGuardedNeeded_of_noImportIf _ hno]
  simp [refs_types, refs_func, instrs_types, instrs_func, typeRefs_const, isModuleIf_func]
  rfl

theorem types_eq (b : BitVec 64) (s : String) :
    ({ name := none,
       fields := [constI64TypesField (constI64FieldCtx b).info.remap, constI64FuncField s] } :
      Target.Text.Module) = constI64Lowered s := by
  with_unfolding_all rfl

theorem lowerModuleAll_constI64AstAt_of (b : BitVec 64) (ls : ConstLocs) (lc : Loc)
    (op : Located UnOp) (a ai ac : Annot) (h hi hc : Hints) (store : Elab.Store)
    (hE : Elab.run constI64Env
        (Elab.elabFuncWith (Elab.configWith [("f_0", "t_0", false)] false) [] [.i64]
          [i64LitAt b ls.lo ls.lop ls.li lc] ls.fnField none) =
      .ok ([typedI64Lit b op a ai ac h hi hc], store))
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hhc : Lower.Hints.isEmpty hc = true)
    (hT : (typingI64 b store).valType? (typedI64Leaf b a ai h hi) = some .i64) :
    Lower.lowerModuleAll (constI64AstAt b ls lc) {} =
      .ok (constI64Lowered (Literal.intSpelling b),
        [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  rw [lowerModuleAll_constI64AstAt_elab, hE]
  simp only [Lower.liftDiag, Except.mapError, hb]
  erw [lowerFuncWith_i64 b ls.fnId ls.fnTy ls.attrVal ls.attrSpan store op a ai ac h hi hc
    hop hh hhc hT]
  simp only [hb]
  rw [postPass_i64, types_eq]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LowerI64Out
