module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstWitness.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLit.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPostFunc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPost.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerConstOut.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerConfig.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseString.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.InstrItems
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: the lowering driver on the constant template at any locations

1. Every driver stage on `constAstAt b ls`, with the locations symbolic (`*_at`). The stages
   never inspect a location, so each closes as on `constAst b`.
2. `constFieldCtxAt b ls` agrees with `constFieldCtx b` on `cfg`, `info` and `lanes`.
3. `lowerModuleAll_constAstAt_of`: the driver returns `constLowered (intSpelling b)` from the
   located elaboration witness, discharged by `constElabWitnessAt_holds`.
4. Relocation inversion (`*_inv`, `constAstAt_of_reloc`): a module equal to `constAst b` up to
   locations is `constAstAt b ls` for some `ls`, its hints empty.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem intLitAt_dummy (b : BitVec 32) :
    intLitAt b Loc.dummy Loc.dummy Loc.dummy = Convert.intLit .i32 b := by
  with_unfolding_all rfl

theorem constAstAt_dummy (b : BitVec 32) : constAstAt b .dummy = constAst b := by
  simp only [constAst, typeName_zero, funcName_zero]
  with_unfolding_all rfl

theorem expandSplices_at (b : BitVec 32) (ls : ConstLocs) :
    Lower.expandSplices (constAstAt b ls) = .ok (constAstAt b ls) := by
  with_unfolding_all rfl

theorem flatten_at (b : BitVec 32) (ls : ConstLocs) :
    Lower.flattenConditionals (constAstAt b ls) = constAstAt b ls := by
  with_unfolding_all rfl

theorem checkTypeNames_at (b : BitVec 32) (ls : ConstLocs) :
    Lower.Check.checkTypeNames (constAstAt b ls) = .ok () := by
  simp [Lower.Check.checkTypeNames, constAstAt, Lower.Check.reservedTypeNames]
  with_unfolding_all rfl

theorem checkModule_at (b : BitVec 32) (ls : ConstLocs) :
    Lower.Check.checkModule (constAstAt b ls) = .ok () := by
  unfold Lower.Check.checkModule
  rw [checkTypeNames_at]
  with_unfolding_all rfl

theorem collectEnv_at (b : BitVec 32) (ls : ConstLocs) :
    Lower.collectEnv (constAstAt b ls) = .ok (constEnvTypes, constEnv) := by
  with_unfolding_all rfl


theorem declares_at (b : BitVec 32) (ls : ConstLocs) :
    Lower.declaresCustomDescriptors (constAstAt b ls) = false := by with_unfolding_all rfl
theorem uses_at (b : BitVec 32) (ls : ConstLocs) :
    Lower.Check.usesCustomDescriptors (constAstAt b ls) = false := by with_unfolding_all rfl
theorem customOn_at (b : BitVec 32) (ls : ConstLocs) (opts : Lower.ModuleOptions) :
    Lower.customDescriptorsOn (constAstAt b ls) opts =
      ((opts.features.reverse.find? (·.1 == .customDescriptors)).map (·.2)).getD false := by
  simp [Lower.customDescriptorsOn, declares_at]
theorem checkFeatures_at (b : BitVec 32) (ls : ConstLocs) (cliOff enabled : Bool) :
    Lower.Check.checkFeatures (constAstAt b ls) (Lower.declaresCustomDescriptors (constAstAt b ls))
      cliOff enabled = .ok () := by
  simp [Lower.Check.checkFeatures, declares_at, uses_at]; rfl
theorem checkCompact_at (b : BitVec 32) (ls : ConstLocs) (features : List (Silmaril.Wasm.Wax.Full.Feature × Bool)) :
    Lower.DeclaredFeatures.checkCompactImports (constAstAt b ls) features = .ok () := by
  with_unfolding_all rfl
theorem compactOn_at (b : BitVec 32) (ls : ConstLocs) (c : Bool) :
    Lower.DeclaredFeatures.compactImportsOn (constAstAt b ls) c = c := by
  with_unfolding_all cases c <;> rfl

theorem passes_at (b : BitVec 32) (ls : ConstLocs) :
    Lower.lowerModuleAll (constAstAt b ls) {} = (do
      let pre ← Lower.lowerFields { constFieldCtxAt b ls with globalsOnly := true } (constAstAt b ls)
        { env := constEnv }
      let st ← Lower.lowerFields
        { constFieldCtxAt b ls with allDefined := pre.defined, allGlobals := pre.env.globals }
        (constAstAt b ls) { env := constEnv }
      postPassOf (constFieldCtxAt b ls).info.remap st) := by
  unfold Lower.lowerModuleAll
  have hf := fun c e => checkFeatures_at b ls c e
  rw [declares_at] at hf
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  simp only [expandSplices_at, hb, checkModule_at, flatten_at,
    collectEnv_at, declares_at, checkCompact_at, compactOn_at, customOn_at, hf, pure_bind]
  with_unfolding_all rfl

theorem globals_at (b : BitVec 32) (ls : ConstLocs) :
    Lower.lowerFields { constFieldCtxAt b ls with globalsOnly := true } (constAstAt b ls)
      { env := constEnv } =
      .ok { env := constEnv, out := [constTypesField (constFieldCtxAt b ls).info.remap],
            prov := [.leaf 0] } := by
  with_unfolding_all rfl


theorem body_instrItems_at (b : BitVec 32) (lo lop li : Loc) :
    [intLitAt b lo lop li].flatMap Conditions.instrItems = [] := by
  have hint (s : String) (l : Loc) : Conditions.instrItems (.mk (.int s) l {}) = [] :=
    Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h) (by simp [Conditions.instrChildren])
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  unfold intLitAt
  split
  · exact Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
      (by simp [Conditions.instrChildren, hint])
  · exact hint _ _

theorem typeStep_at (b : BitVec 32) (ls : ConstLocs) : Lower.lowerLocatedRec
      ⟨.type_ [⟨(⟨"t_0", ls.tyId⟩, (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType)),
        ls.tyEntry⟩], ls.tyField⟩
      { env := constEnv } { constFieldCtxAt b ls with allDefined := [], allGlobals := [] } =
    .ok { env := constEnv, out := [constTypesField (constFieldCtxAt b ls).info.remap],
          prov := [.leaf 0] } := by
  with_unfolding_all rfl

theorem second_at (b : BitVec 32) (ls : ConstLocs) :
    Lower.lowerFields { constFieldCtxAt b ls with allDefined := [], allGlobals := [] }
        (constAstAt b ls) { env := constEnv } = (do
      let (typed, store) ← Lower.liftDiag (Elab.run constEnv
        (Elab.elabFuncWith (constFieldCtxAt b ls).cfg [] [.i32] [intLitAt b ls.lo ls.lop ls.li]
          ls.fnField none))
      let field ← Lower.lowerFuncWith (constFieldCtxAt b ls).lanes
        ⟨store, { remap := (constFieldCtxAt b ls).info.remap,
                  structFields := (constFieldCtxAt b ls).info.structFields }⟩
        ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩) typed
        [exportRunAt ls.attrVal ls.attrSpan] none
      let guarded ← Lower.guardedExportFields .func "f_0" [exportRunAt ls.attrVal ls.attrSpan]
      let added := [field] ++ Lower.startFields "f_0" [exportRunAt ls.attrVal ls.attrSpan] ++ guarded
      pure { env := constEnv, out := constTypesField (constFieldCtxAt b ls).info.remap :: added,
             prov := .leaf 0 :: .func 0 (Lower.stmtNodes (fun _ _ => none) []) ::
               List.replicate (added.length - 1) (.leaf 0),
             provComplete := !added.any isModuleIf }) := by
  simp only [constAstAt, Lower.lowerFields, Lower.lowerFieldsRec]
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  rw [typeStep_at, hb]
  have h1 : (constFieldCtxAt b ls).globalsOnly = false := rfl
  have h2 : (constFieldCtxAt b ls).opts.owners = none := rfl
  have h3 : (constFieldCtxAt b ls).run = 0 := rfl
  have h4 : (constFieldCtxAt b ls).opts.collectForms = false := rfl
  have h5 : Lower.funcSigOf constEnv.types (some ⟨"t_0", ls.fnTy⟩)
      (some { params := [], results := [ValType.i32] }) = .ok ⟨[], [.i32]⟩ := rfl
  simp only [Lower.lowerLocatedRec, Lower.lowerField,
    body_instrItems_at, h1, h2, h3, h4, h5, hb, Bool.false_eq_true, ↓reduceIte, pure_bind,
    bind_assoc]
  with_unfolding_all rfl


theorem ctx_cfg (b : BitVec 32) (ls : ConstLocs) : (constFieldCtxAt b ls).cfg = (constFieldCtx b).cfg := by
  show Elab.configWith (Lower.funcRefsOf (constAstAt b ls) false) false =
    Elab.configWith (Lower.funcRefsOf (constAst b) false) false
  rw [funcRefsOf_constAst]
  with_unfolding_all rfl

theorem ctx_info (b : BitVec 32) (ls : ConstLocs) : (constFieldCtxAt b ls).info = (constFieldCtx b).info := by
  unfold constFieldCtx
  rw [← constAstAt_dummy]
  with_unfolding_all rfl

theorem ctx_lanes (b : BitVec 32) (ls : ConstLocs) : (constFieldCtxAt b ls).lanes = (constFieldCtx b).lanes := rfl


theorem lowerFuncWith_at (b : BitVec 32) (lfi lft lv lsp : Loc) (store : Elab.Store) (op : Located UnOp)
    (a ai : Annot) (h hi : Hints) (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : (constTyping b store).valType? (typedIntLeaf b a ai h hi) = some .i32) :
    Lower.lowerFuncWith (constFieldCtx b).lanes (constTyping b store)
      ⟨"f_0", lfi⟩ (some ⟨"t_0", lft⟩) (some ⟨[], [.i32]⟩) [typedIntLit b op a ai h hi]
      [exportRunAt lv lsp] none = .ok (constFuncField (Decompile.Literal.intSpelling b)) := by
  have hl := lowerFuncWith_typedIntLit b store op a ai h hi hop hh hT
  unfold Lower.lowerFuncWith at hl ⊢
  have e2 : Lower.exports "f_0" [exportRunAt lv lsp] = Lower.exports "f_0" [exportRun] := by
    with_unfolding_all rfl
  have e3 : Lower.compilationPriority [exportRunAt lv lsp] = Lower.compilationPriority [exportRun] := by
    with_unfolding_all rfl
  simp only [Located.noLoc] at hl
  simp only [Option.map_some, e2, e3]
  exact hl

theorem startFields_at (lv lsp : Loc) : Lower.startFields "f_0" [exportRunAt lv lsp] = [] := by
  with_unfolding_all rfl
theorem guarded_at (lv lsp : Loc) : Lower.guardedExportFields .func "f_0" [exportRunAt lv lsp] = .ok [] := by
  with_unfolding_all rfl

theorem lowerModuleAll_constAstAt_of (b : BitVec 32) (ls : ConstLocs)
    (hW : ConstElabWitnessAt b ls.fnField ls.lo ls.lop ls.li) :
    Lower.lowerModuleAll (constAstAt b ls) {} =
      .ok (constLowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  obtain ⟨op, a, ai, h, hi, store, hE, hop, hh, hT⟩ := hW
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  rw [passes_at, globals_at, hb]
  erw [second_at]
  rw [ctx_cfg, hE]
  rw [show Lower.liftDiag (Except.ok ([typedIntLit b op a ai h hi], store)) =
    Except.ok ([typedIntLit b op a ai h hi], store) from rfl, hb]
  dsimp only
  rw [ctx_lanes, ctx_info]
  erw [lowerFuncWith_at b ls.fnId ls.fnTy ls.attrVal ls.attrSpan store op a ai h hi hop hh hT]
  rw [hb, guarded_at, hb, startFields_at]
  simp only [List.append_nil, pure_bind]
  erw [postPassOf_func]
  have r1 := recSentinel_const b (Decompile.Literal.intSpelling b)
  have r2 := synthesizedFields_const b (Decompile.Literal.intSpelling b)
  simp only [constFuncField] at r1 r2
  rw [r1, hb, r2]
  simp only [List.append_nil, List.map_nil]
  with_unfolding_all rfl

theorem hints_inv {l : Loc} {h : Hints} (H : relocHints l h = {}) : h = {} := by
  obtain ⟨b, f, t⟩ := h
  cases b <;> cases f <;> cases t <;> simp [relocHints] at H ⊢

theorem valType_inv {l : Loc} {t : ValType} (H : relocValType l t = .i32) : t = .i32 := by
  cases t <;> simp [relocValType] at H ⊢

theorem funcType_inv {l : Loc} {s : FuncType} (H : relocFuncType l s = ⟨[], [.i32]⟩) :
    s = ⟨[], [.i32]⟩ := by
  obtain ⟨ps, rs⟩ := s
  simp only [relocFuncType, FuncType.mk.injEq, List.map_eq_nil_iff, List.map_eq_singleton_iff] at H
  obtain ⟨rfl, t, rfl, ht⟩ := H
  rw [valType_inv ht]

theorem subType_inv {l : Loc} {s : SubType}
    (H : relocSubType l s = ⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩) :
    s = ⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ := by
  obtain ⟨c, sup, fin, d, ds⟩ := s
  simp only [relocSubType, SubType.mk.injEq, Option.map_eq_none_iff] at H
  obtain ⟨hc, rfl, rfl, rfl, rfl⟩ := H
  cases c <;> simp only [relocCompType, reduceCtorEq, CompType.func.injEq] at hc
  rw [funcType_inv hc]

theorem int_inv {l l' : Loc} {i : Instr Loc} {s : String}
    (H : relocInstr l i = .mk (.int s) l' {}) : ∃ li, i = .mk (.int s) li {} := by
  obtain ⟨d, li, h⟩ := i
  simp only [relocInstr, Instr.mk.injEq] at H
  obtain ⟨hd, -, hh⟩ := H
  cases d <;> simp only [relocDesc, reduceCtorEq, InstrDesc.int.injEq] at hd
  subst hd
  exact ⟨li, by rw [hints_inv hh]⟩

theorem neg_inv {l l1 l2 l3 : Loc} {i : Instr Loc} {s : String}
    (H : relocInstr l i = .mk (.unOp ⟨.neg, l1⟩ (.mk (.int s) l2 {})) l3 {}) :
    ∃ lo lop li, i = .mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) li {})) lo {} := by
  obtain ⟨d, lo, h⟩ := i
  simp only [relocInstr, Instr.mk.injEq] at H
  obtain ⟨hd, -, hh⟩ := H
  cases d <;> simp only [relocDesc, reduceCtorEq, InstrDesc.unOp.injEq] at hd
  rename_i op a
  obtain ⟨ho, ha⟩ := hd
  obtain ⟨li, rfl⟩ := int_inv ha
  obtain ⟨od, lop⟩ := op
  simp only [relocLocated, Located.mk.injEq] at ho
  obtain ⟨rfl, -⟩ := ho
  exact ⟨lo, lop, li, by rw [hints_inv hh]⟩

theorem string_inv {l l' : Loc} {i : Instr Loc} {bs : List UInt8}
    (H : relocInstr l i = .mk (.string none bs) l' {}) : ∃ lv, i = .mk (.string none bs) lv {} := by
  obtain ⟨d, lv, h⟩ := i
  simp only [relocInstr, Instr.mk.injEq] at H
  obtain ⟨hd, -, hh⟩ := H
  cases d <;> simp only [relocDesc, reduceCtorEq, InstrDesc.string.injEq, Option.map_eq_none_iff] at hd
  obtain ⟨rfl, rfl⟩ := hd
  exact ⟨lv, by rw [hints_inv hh]⟩


theorem constAstAt_of_reloc (b : BitVec 32) {p : Module Loc}
    (H : relocModule Loc.dummy p = constAstAt b .dummy) : ∃ ls, p = constAstAt b ls := by
  rcases p with _ | ⟨⟨d1, l1⟩, _ | ⟨⟨d2, l2⟩, _ | ⟨f3, p⟩⟩⟩ <;>
    simp only [relocModule, relocLocatedFields, relocLocatedField, constAstAt, reduceCtorEq,
      List.cons.injEq, Located.mk.injEq, and_false, List.nil_eq] at H
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, -⟩ := H
  cases d1 <;> simp only [relocField, reduceCtorEq, ModuleField.type_.injEq] at h1
  cases d2 <;> simp only [relocField, reduceCtorEq] at h2
  rename_i r x t sg bd as
  obtain ⟨lb, body⟩ := bd
  simp only [ModuleField.func.injEq, Prod.mk.injEq] at h2
  obtain ⟨hx, ht, hs, ⟨hlb, hbody⟩, has⟩ := h2
  -- the type field
  simp only [relocRecType, List.map_eq_singleton_iff] at h1
  obtain ⟨⟨⟨⟨tn, tl⟩, st⟩, le⟩, rfl, he⟩ := h1
  simp only [relocIdent, Located.mk.injEq, Prod.mk.injEq] at he
  obtain ⟨⟨⟨rfl, -⟩, hst⟩, -⟩ := he
  rw [subType_inv hst]
  -- the function field
  obtain ⟨xn, xl⟩ := x
  simp only [relocIdent, Located.mk.injEq] at hx
  obtain ⟨rfl, -⟩ := hx
  cases t with
  | none => simp at ht
  | some t =>
  obtain ⟨tn', tl'⟩ := t
  simp only [Option.map_some, Option.some.injEq, relocIdent, Located.mk.injEq] at ht
  obtain ⟨rfl, -⟩ := ht
  cases sg with
  | none => simp at hs
  | some sg =>
  simp only [Option.map_some, Option.some.injEq] at hs
  rw [funcType_inv hs]
  cases lb with
  | some _ => simp at hlb
  | none =>
  simp only [List.map_eq_singleton_iff] at has
  obtain ⟨⟨an, av, ag, asp⟩, rfl, ha⟩ := has
  simp only [exportRunAt, relocAttribute, Attribute.mk.injEq, Option.map_eq_none_iff] at ha
  obtain ⟨rfl, hv, rfl, -⟩ := ha
  cases av with
  | none => simp [relocOptInstr] at hv
  | some v =>
  simp only [relocOptInstr, Option.some.injEq] at hv
  obtain ⟨lv, rfl⟩ := string_inv hv
  rcases body with _ | ⟨i, _ | ⟨_, _⟩⟩ <;> simp [relocInstrs] at hbody
  unfold intLitAt at hbody
  split at hbody
  · rename_i hneg
    obtain ⟨lo, lop, li, rfl⟩ := neg_inv hbody
    exact ⟨⟨l1, le, tl, l2, xl, tl', lv, asp, lo, lop, li⟩, by simp [constAstAt, intLitAt, exportRunAt, hneg]⟩
  · rename_i hneg
    obtain ⟨lo, rfl⟩ := int_inv hbody
    exact ⟨⟨l1, le, tl, l2, xl, tl', lv, asp, lo, lo, lo⟩, by simp [constAstAt, intLitAt, exportRunAt, hneg]⟩


theorem lowerModuleAll_constAstAt (b : BitVec 32) (ls : ConstLocs) :
    Lower.lowerModuleAll (constAstAt b ls) {} =
      .ok (constLowered (Literal.intSpelling b),
        [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) :=
  lowerModuleAll_constAstAt_of b ls (constElabWitnessAt_holds b _ _ _ _)

theorem lowerModuleAll_constAst (b : BitVec 32) :
    Lower.lowerModuleAll (constAst b) {} =
      .ok (constLowered (Literal.intSpelling b),
        [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) := by
  rw [← constAstAt_dummy]
  exact lowerModuleAll_constAstAt b .dummy

theorem lowerModule_constAstAt (b : BitVec 32) (ls : ConstLocs) :
    Lower.lowerModule (constAstAt b ls) = .ok (constLowered (Literal.intSpelling b)) := by
  unfold Lower.lowerModule Lower.lowerModuleProv
  rw [lowerModuleAll_constAstAt b ls]
  rfl

theorem lowerModule_constAst (b : BitVec 32) :
    Lower.lowerModule (constAst b) = .ok (constLowered (Literal.intSpelling b)) := by
  rw [← constAstAt_dummy]
  exact lowerModule_constAstAt b .dummy

theorem parseString_constText_constAstAt (b : BitVec 32) :
    ∃ ls, parseString (constText b) = .ok (constAstAt b ls) := by
  have h := parseString_constText b
  cases hp : parseString (constText b) with
  | error e => rw [hp] at h; cases h
  | ok p =>
    rw [hp] at h
    have hr : relocModule Loc.dummy p = constAstAt b .dummy := by
      rw [constAstAt_dummy]; simpa [Except.map] using h
    obtain ⟨ls, rfl⟩ := constAstAt_of_reloc b hr
    exact ⟨ls, rfl⟩

theorem lowerModule_parse (b : BitVec 32) (p : Module Loc)
    (hp : parseString (constText b) = .ok p) :
    Lower.lowerModule p = .ok (constLowered (Literal.intSpelling b)) := by
  obtain ⟨ls, hls⟩ := parseString_constText_constAstAt b
  rw [hp] at hls
  cases hls
  exact lowerModule_constAstAt b ls

theorem compileCore_constAst (b : BitVec 32) :
    RoundTrip.compileCore (constAst b) = .ok (constI32 b) := by
  rw [compileCore_eq, lowerModule_constAst b]
  have := resolveToCore_constLowered _ _ (Literal.intBits_intSpelling (by decide) b)
  rw [toUInt32_toNat_toBitVec] at this
  exact this

theorem pipeline_constI32_self (b : BitVec 32) :
    RoundTrip.pipeline (constI32 b) = .ok (constI32 b) := by
  have hlow := lowerModule_constAst b
  refine pipeline_constI32 b hlow fun p w hp hw => ?_
  rw [hlow] at hw
  cases hw
  exact lowerModule_parse b p hp

theorem relocModule_constAst (b : BitVec 32) : relocModule Loc.dummy (constAst b) = constAst b := by
  rw [← constAstAt_dummy]
  unfold constAstAt intLitAt
  split <;> rfl

theorem lowerModule_of_sameUpToLoc (b : BitVec 32) (p : Module Loc)
    (h : SameUpToLoc p (constAst b)) :
    Lower.lowerModule p = .ok (constLowered (Literal.intSpelling b)) := by
  have hr : relocModule Loc.dummy p = constAstAt b .dummy := by
    rw [constAstAt_dummy, ← relocModule_constAst b]
    exact (sameUpToLoc_iff Loc.dummy).mp h
  obtain ⟨ls, rfl⟩ := constAstAt_of_reloc b hr
  exact lowerModule_constAstAt b ls

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
