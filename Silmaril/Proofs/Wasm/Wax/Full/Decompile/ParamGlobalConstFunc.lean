module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFunc.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.GetGlobal.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.FuncOwner.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.InstrItems

set_option linter.unusedSimpArgs false

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstFunc

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem exports_runAt (name : String) (lv lsp : Loc) :
    exports name [exportRunAt lv lsp] = .ok ["run"] := by
  with_unfolding_all rfl

theorem compilationPriority_runAt (lv lsp : Loc) :
    compilationPriority [exportRunAt lv lsp] = none := by
  with_unfolding_all rfl

theorem lowerFuncWith_get (L : GC.LEnv) (T : Typing) (n ty : Ident) (lv lsp : Loc) (x : Ident)
    (a : Annot) (h : Hints) (hh : Hints.isEmpty h = true) :
    lowerFuncWith (lanesWith L) T n (some ty) (some ⟨[], [.i32]⟩) [.mk (.get x) a h]
        [exportRunAt lv lsp] none =
      .ok (.func (some n.desc) (some (index T.info.remap ty), some (funcType T.info.remap ⟨[], [.i32]⟩))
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

theorem funcType_i32 (remap : String → String) :
    funcType remap ⟨[], [.i32]⟩ = ⟨#[], #[.i32]⟩ := by
  with_unfolding_all rfl

theorem funcStep_gConstAstAt (ls : ConstLocs) (gl : GReadLocs) (f : Located (ModuleField Loc))
    (hf : f.loc = ls.fnField) (st : FieldState) (C : FieldCtx) (L : GC.LEnv)
    (hL : C.lanes = lanesWith L) (hcf : C.opts.collectForms = false)
    (G : List (String × Bool × ValType)) (r : Loc → Bool → Option Nat)
    (store : Elab.Store) (x : Ident) (a : Annot) (h : Hints)
    (hel : Elab.run { st.env with globals := G }
      (Elab.elabFuncWith C.cfg [] [.i32] [gConstGetAt gl] ls.fnField none) =
      .ok ([.mk (.get x) a h], store))
    (hx : x.desc = "g_0") (hh : Hints.isEmpty h = true) :
    FuncOwner.funcStep f ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩) none
        [gConstGetAt gl] [exportRunAt ls.attrVal ls.attrSpan] st C G r =
      .ok { st with
        out := st.out ++ [.func (some "f_0") (some (.id (C.info.remap "t_0")), some ⟨#[], #[.i32]⟩)
          [] [.globalGet (.id (C.info.remap "g_0"))] ["run"] none]
        prov := st.prov ++
          [.func C.run (stmtNodes r ([gConstGetAt gl].flatMap Conditions.instrItems))] } := by
  have hlow := lowerFuncWith_get L ⟨store, { C.info with sideRemap := fun _ _ => none }⟩
    ⟨"f_0", ls.fnId⟩ ⟨"t_0", ls.fnTy⟩ ls.attrVal ls.attrSpan x a h hh
  rw [hx] at hlow
  unfold FuncOwner.funcStep
  simp only [hf, hL] at *
  simp [funcSigOf, liftDiag, hel, hlow, bind, Except.bind, pure, Except.pure, Except.mapError,
    startFields_runAt, guardedExportFields_runAt, funcType_i32, index, hcf]

theorem instrItems_gConstGetAt (gl : GReadLocs) : Conditions.instrItems (gConstGetAt gl) = [] :=
  Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
    (by simp [Conditions.instrChildren])

/-- The function field of `gConstAstAt b ls gl`. -/
theorem gConstAstAt_getElem_two (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) :
    (gConstAstAt b ls gl)[2]? = some ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩)
      (some ⟨[], [.i32]⟩) (none, [gConstGetAt gl]) [exportRunAt ls.attrVal ls.attrSpan],
      ls.fnField⟩ := rfl

theorem lowerLocatedRec_gConstAstAt_func_noOwner (ls : ConstLocs) (gl : GReadLocs)
    (st : FieldState) (C : FieldCtx) (L : GC.LEnv) (hL : C.lanes = lanesWith L)
    (hown : C.opts.owners = none) (hg : C.globalsOnly = false)
    (hcf : C.opts.collectForms = false)
    (store : Elab.Store) (x : Ident) (a : Annot) (h : Hints)
    (hel : Elab.run { st.env with globals := (st.env.globals ++
        C.allGlobals.filter (fun (g, _, _) => !(st.env.globals.any (·.1 == g)))) }
      (Elab.elabFuncWith C.cfg [] [.i32] [gConstGetAt gl] ls.fnField none) =
      .ok ([.mk (.get x) a h], store))
    (hx : x.desc = "g_0") (hh : Hints.isEmpty h = true) :
    lowerLocatedRec ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩)
        (none, [gConstGetAt gl]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩ st C =
      .ok { st with
        out := st.out ++ [.func (some "f_0") (some (.id (C.info.remap "t_0")), some ⟨#[], #[.i32]⟩)
          [] [.globalGet (.id (C.info.remap "g_0"))] ["run"] none]
        prov := st.prov ++
          [.func C.run (stmtNodes (fun _ _ => none) ([gConstGetAt gl].flatMap Conditions.instrItems))] } := by
  rw [lowerLocatedRec, FuncOwner.lowerField_func_noOwner _ _ _ _ _ _ _ _ st C hown hg]
  exact funcStep_gConstAstAt ls gl _ rfl st C L hL hcf _ _ store x a h hel hx hh

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstFunc
