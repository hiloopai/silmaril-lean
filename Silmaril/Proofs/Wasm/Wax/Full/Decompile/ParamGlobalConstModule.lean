module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldPasses.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.InstrItems

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstModule

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

variable (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs)

theorem checkTypeNames_g : Lower.Check.checkTypeNames (gConstAstAt b ls gl) = .ok () := by
  simp [Lower.Check.checkTypeNames, gConstAstAt, Lower.Check.reservedTypeNames]
  with_unfolding_all rfl
theorem checkModule_g : Lower.Check.checkModule (gConstAstAt b ls gl) = .ok () := by
  unfold Lower.Check.checkModule
  rw [checkTypeNames_g]
  with_unfolding_all rfl
theorem declares_g : Lower.declaresCustomDescriptors (gConstAstAt b ls gl) = false := by with_unfolding_all rfl
theorem uses_g : Lower.Check.usesCustomDescriptors (gConstAstAt b ls gl) = false := by with_unfolding_all rfl
theorem checkCompact_g (features : List (Silmaril.Wasm.Wax.Full.Feature × Bool)) :
    Lower.DeclaredFeatures.checkCompactImports (gConstAstAt b ls gl) features = .ok () := by
  with_unfolding_all rfl
theorem compactOn_g (c : Bool) : Lower.DeclaredFeatures.compactImportsOn (gConstAstAt b ls gl) c = c := by
  with_unfolding_all cases c <;> rfl
theorem checkFeatures_g (cliOff enabled : Bool) :
    Lower.Check.checkFeatures (gConstAstAt b ls gl) (Lower.declaresCustomDescriptors (gConstAstAt b ls gl))
      cliOff enabled = .ok () := by
  simp [Lower.Check.checkFeatures, declares_g, uses_g]; rfl
theorem customOn_g (opts : Lower.ModuleOptions) :
    Lower.customDescriptorsOn (gConstAstAt b ls gl) opts =
      ((opts.features.reverse.find? (·.1 == .customDescriptors)).map (·.2)).getD false := by
  simp [Lower.customDescriptorsOn, declares_g]
theorem collectEnv_g : Lower.collectEnv (gConstAstAt b ls gl) = .ok (constEnvTypes, constEnv) := by
  with_unfolding_all rfl
theorem expandSplices_g : Lower.expandSplices (gConstAstAt b ls gl) = .ok (gConstAstAt b ls gl) := by
  with_unfolding_all rfl
theorem flatten_g : Lower.flattenConditionals (gConstAstAt b ls gl) = gConstAstAt b ls gl := by
  with_unfolding_all rfl
theorem passes_g :
    Lower.lowerModuleAll (gConstAstAt b ls gl) {} = (do
      let pre ← Lower.lowerFields { gConstFieldCtxAt b ls gl with globalsOnly := true }
        (gConstAstAt b ls gl) { env := constEnv }
      let st ← Lower.lowerFields
        { gConstFieldCtxAt b ls gl with allDefined := pre.defined, allGlobals := pre.env.globals }
        (gConstAstAt b ls gl) { env := constEnv }
      postPassOf (gConstFieldCtxAt b ls gl).info.remap st) := by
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
theorem remap_t0 : (gConstFieldCtxAt b ls gl).info.remap "t_0" = "t_0" := by
  simp [gConstFieldCtxAt, Lower.Reuse.remap]
theorem remap_g0 : (gConstFieldCtxAt b ls gl).info.remap "g_0" = "g_0" := by
  simp [gConstFieldCtxAt, Lower.Reuse.remap]
theorem refs_types : Lower.fieldTypeRefs gConstTypesField = [] := by with_unfolding_all rfl
theorem refs_global (s : String) :
    Lower.fieldTypeRefs (.global (some "g_0") ⟨false, .i32⟩ [.const (.i32 s)] []) = [] := by
  with_unfolding_all rfl
theorem refs_func : Lower.fieldTypeRefs (gConstFuncField id) = ["t_0"] := by with_unfolding_all rfl
theorem instrs_types : Lower.fieldInstrs gConstTypesField = [] := by with_unfolding_all rfl
theorem instrs_global (s : String) :
    Lower.fieldInstrs (.global (some "g_0") ⟨false, .i32⟩ [.const (.i32 s)] []) = [.const (.i32 s)] := by
  with_unfolding_all rfl
theorem instrs_func : Lower.fieldInstrs (gConstFuncField id) = [.globalGet (.id "g_0")] := by
  with_unfolding_all rfl
theorem typeRefs_const (s : String) : Lower.typeRefs (.const (.i32 s)) = [] := by with_unfolding_all rfl
theorem typeRefs_get : Lower.typeRefs (.globalGet (.id "g_0")) = [] := by with_unfolding_all rfl
theorem foldOrder_nil : Lower.HashOrder.foldOrder ([] : List String) = [] := by with_unfolding_all rfl
theorem sentinel_g (s : String) :
    ((gConstOut s).flatMap fun f => Lower.fieldTypeRefs f ++ (Lower.fieldInstrs f).flatMap Lower.typeRefs).find?
      (·.startsWith "<rec-reuse:") = none := by
  simp [gConstOut, refs_types, refs_global, refs_func, instrs_types, instrs_global, instrs_func,
    typeRefs_const, typeRefs_get]
theorem refFuncs_get :
    Lower.refFuncs (Target.preorderList [Target.Instr.globalGet (.id "g_0") (R := Target.Spelling.text)]) =
      [] := by
  with_unfolding_all rfl
theorem refFuncs_const (s : String) :
    Lower.refFuncs [Target.Instr.const (.i32 s) (R := Target.Spelling.text)] = [] := by
  with_unfolding_all rfl
theorem synth_g (s : String) (r : String → String) : Lower.synthesizedFields r [] (gConstOut s) = [] := by
  simp [Lower.synthesizedFields, gConstOut, refs_types, refs_global, refs_func, instrs_types,
    instrs_global, instrs_func, typeRefs_const, typeRefs_get, foldOrder_nil]
  simp [gConstTypesField, gConstFuncField, refFuncs_get, refFuncs_const, foldOrder_nil]
theorem reorder_g (s : String) : Lower.reorderGuarded (gConstOut s) = gConstOut s := by with_unfolding_all rfl
theorem reorderNeeded_g (s : String) : Lower.reorderGuardedNeeded (gConstOut s) = false := by with_unfolding_all rfl
theorem funcField_id : gConstFuncField (gConstFieldCtxAt b ls gl).info.remap = gConstFuncField id := by
  simp only [gConstFuncField, remap_t0, remap_g0, id]
theorem postPass_g (C : Lower.FieldCtx) (hC : C.info.remap = (gConstFieldCtxAt b ls gl).info.remap)
    (hrun : C.run = 0) :
    postPassOf (gConstFieldCtxAt b ls gl).info.remap (gConstFieldsState b gl C constEnv) =
      .ok (gConstLowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  have hout : (gConstFieldsState b gl C constEnv).out = gConstOut (Decompile.Literal.intSpelling b) := by
    simp only [gConstFieldsState, gConstPrefixState, hC, funcField_id, gConstOut, List.cons_append,
      List.nil_append]
  unfold postPassOf
  simp only [hout, sentinel_g, Bool.not_false, synth_g, List.append_nil, reorder_g, reorderNeeded_g,
    List.map_nil]
  simp only [gConstFieldsState, gConstPrefixState, instrItems_get gl, hrun]
  simp [gConstOut, gConstLowered, gConstTypesField, gConstFuncField, pure, Except.pure]
theorem lowerModuleAll_g :
    Lower.lowerModuleAll (gConstAstAt b ls gl) {} =
      .ok (gConstLowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  rw [passes_g, firstPass_default b ls gl (gConstFieldCtxAt b ls gl) constEnv _ false rfl rfl]
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  rw [hb, secondPass_default b ls gl _ constEnv _ false _ rfl rfl rfl rfl rfl, hb]
  exact postPass_g b ls gl _ rfl rfl
theorem lowerModule_g :
    Lower.lowerModule (gConstAstAt b ls gl) = .ok (gConstLowered (Decompile.Literal.intSpelling b)) := by
  unfold Lower.lowerModule Lower.lowerModuleProv
  rw [lowerModuleAll_g]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstModule
