module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestPreLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLines.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncText.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPreLayout

@[expose] public section

/-! # Proofs: pre-layout facts for nested bodies, and the module layout around them -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NestPreLayout

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Target
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxWat
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout

/-! ## Body facts -/

theorem nestFixed_of_bodyFixed {body : List TInstr} (h : BodyFixed body) : NestFixed body where
  sugar := h.sugar
  check := h.check
  aliases := h.aliases
  refFree := h.refFree
  ifFree := h.ifFree

theorem nestFixed_append {a b : List TInstr} (ha : NestFixed a) (hb : NestFixed b) :
    NestFixed (a ++ b) where
  sugar := by rw [sugar_instrs_append, ha.sugar, hb.sugar]
  check := by rw [check_append, ha.check, hb.check]; rfl
  aliases := fun ds => by rw [aliases_instrs_append, ha.aliases ds, hb.aliases ds]; rfl
  refFree := by
    have h1 := ha.refFree
    have h2 := hb.refFree
    simp only [Resolve.refFuncs] at h1 h2 ⊢
    rw [preorder_append, List.filterMap_append, h1, h2]; rfl
  ifFree := fun id tu ls ex p => by
    have h1 := ha.ifFree id tu ls ex p
    have h2 := hb.ifFree id tu ls ex p
    simp only [Wat.hasIfAnnotation] at h1 h2 ⊢
    rw [ifAny_append, h1, h2]; rfl

theorem blockType_aliases (ds : Aliases.Defs) (t : Silmaril.Wasm.IntType) :
    Aliases.blockType ds (.valType (tval t)) = .ok (.valType (tval t)) := by
  cases t <;>
    simp [Aliases.blockType, Aliases.valType, Aliases.valTypeFuel, tval, Functor.map,
      Except.map, pure, Except.pure]

theorem preorder_valBlock (t : Silmaril.Wasm.IntType) (body : List TInstr) :
    preorderList [valBlock t body] = valBlock t body :: preorderList body := by
  simp [preorderList, Instr.preorder]

/-- **A value block** over a `NestFixed` body is `NestFixed`. -/
theorem nestFixed_valBlock (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : NestFixed body) : NestFixed [valBlock t body] where
  sugar := by simp [SugarExpand.instrs, SugarExpand.instr, h.sugar]
  check := by
    simp only [SugarExpand.checkInstrs, SugarExpand.checkInstr, h.check, bind, Except.bind]
    rfl
  aliases := fun ds => by
    simp only [Aliases.instrs, Aliases.instr, Option.mapM_some, blockType_aliases, h.aliases ds,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  refFree := by
    have h1 := h.refFree
    simp only [Resolve.refFuncs] at h1 ⊢
    rw [preorder_valBlock, List.filterMap_cons, h1]
  ifFree := fun id tu ls ex p => by
    have h1 := h.ifFree id tu ls ex p
    simp only [Wat.hasIfAnnotation] at h1 ⊢
    rw [preorder_valBlock, List.any_cons, h1]
    rfl

/-! ## The module -/

theorem noIf_oneFunc_nest (t : Silmaril.Wasm.IntType) {body : List TInstr} (h : NestFixed body) :
    (oneFuncLowered t body).fields.any Wat.hasIfAnnotation = false := by
  simp only [oneFuncLowered, List.any_cons, List.any_nil, typesField_noIf,
    h.ifFree, Bool.or_false]

theorem expandChecked_oneFunc_nest (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : NestFixed body) :
    SugarExpand.expandChecked (oneFuncLowered t body) = .ok (oneFuncLowered t body) := by
  simp only [SugarExpand.expandChecked, SugarExpand.check, oneFuncLowered,
    SugarExpand.check.checkFields, typesField_check, SugarExpand.check.checkField, h.check]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons,
    List.map_nil, typesField_sugar, SugarExpand.field, h.sugar]

theorem declareRefs_oneFunc_nest (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : NestFixed body) :
    Resolve.declareRefs (oneFuncLowered t body) = oneFuncLowered t body := by
  simp [Resolve.declareRefs, oneFuncLowered, Resolve.fieldImports, typesField, h.refFree]

theorem aliases_oneFunc_nest (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : NestFixed body) :
    Aliases.expand (oneFuncLowered t body) = .ok (oneFuncLowered t body) := by
  have hf : ∀ ds, (oneFuncLowered t body).fields.mapM (Aliases.field ds) =
      .ok [[typesField t], [.func (some "f_0") (funcTypeUse t) [] body ["run"] none]] := by
    intro ds
    simp only [oneFuncLowered, List.mapM_cons, List.mapM_nil]
    rw [typesField_aliases]
    simp only [Aliases.field, funcTypeUse_aliases, h.aliases, List.mapM_nil, bind, Except.bind,
      pure, Except.pure]
  simp only [Aliases.expand, hf, bind, Except.bind, pure, Except.pure]
  rfl

theorem preLayout_oneFunc_nest (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : NestFixed body) :
    (do Aliases.expand (Resolve.declareRefs
        (← SugarExpand.expandChecked (oneFuncLowered t body)))) =
      .ok (oneFuncLowered t body) := by
  rw [expandChecked_oneFunc_nest t h]
  show Aliases.expand (Resolve.declareRefs (oneFuncLowered t body)) = _
  rw [declareRefs_oneFunc_nest t h, aliases_oneFunc_nest t h]

theorem renderModule_oneFunc_nest (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : NestFixed body) (hne : body ≠ []) :
    Wat.renderModule .plain (oneFuncLowered t body) =
      (Wat.renderInstrs body 1).map (oneFuncText t) := by
  have hb : body.isEmpty = false := by simpa using hne
  unfold Wat.renderModule
  simp only [noIf_oneFunc_nest t h, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    expandChecked_oneFunc_nest t h, declareRefs_oneFunc_nest t h, aliases_oneFunc_nest t h,
    bind, Except.bind, pure, Except.pure]
  unfold Wat.renderInstrs
  cases hl : Wat.instrsLines 1 body with
  | error e =>
    simp [oneFuncLowered, typesField, Wat.fieldLines, hb, hl, bind, Except.bind, pure,
      Except.pure, List.mapM_cons, Except.map]
  | ok ls =>
    simp [oneFuncLowered, typesField, Wat.fieldLines, hb, hl, bind, Except.bind, pure,
      Except.pure, List.mapM_cons, List.mapM_nil, Except.map, oneFuncText, headerText,
      waxHeader, treeTypes, treeTypeUse, funcTypeUse, String.append_assoc]
    rfl

/-! ## Instances -/

theorem nestFixed_tcode (t : Silmaril.Wasm.IntType) (e : OpTree) : NestFixed (e.tcode t) :=
  nestFixed_of_bodyFixed (bodyFixed_tcode t e)

theorem nestFixed_rep : NestFixed nestRepBody :=
  nestFixed_append (nestFixed_append (nestFixed_tcode .i32 (.param 0))
    (nestFixed_valBlock .i32 (nestFixed_tcode .i32 nestRepInner)))
    (nestFixed_of_bodyFixed (bodyFixed_binOp _))

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NestPreLayout
