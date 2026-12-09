module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxWat

@[expose] public section

/-! # Proofs: the native printer's pre-layout passes fix bodies and the shared header

Body facts: `BodyFixed` holds for `[]` and is closed under `++` (`bodyFixed_append`), by
`OpTreeWaxWat`'s append lemmas `preorder_append`, `sugar_instrs_append`, `check_append` and
`aliases_instrs_append`. So it holds for any body whose instructions each satisfy it as a
singleton (`bodyFixed_of_forall`). `local.get`, `local.set`, `local.tee`, `global.get`, every
constant and every numeric binary operator do.

Header obligations: the type field and the function's type use are fixed by alias expansion,
pass the sugar check, carry no import, and contain no `(@if …)` (`typesField_*`,
`funcTypeUse_aliases`). These do not depend on the body.

Module: from both, each pass leaves `oneFuncLowered t body` unchanged.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Target
open OpTreeWaxWat

/-! ## Body facts -/

theorem ifAny_append (f : TInstr → Bool) (a b : List TInstr) :
    (Target.preorderList (a ++ b)).any f =
      ((Target.preorderList a).any f || (Target.preorderList b).any f) := by
  rw [preorder_append, List.any_append]

theorem bodyFixed_nil : BodyFixed [] where
  preorder := rfl
  sugar := rfl
  check := rfl
  aliases := fun _ => rfl
  refFree := rfl
  ifFree := fun _ _ _ _ _ => rfl

theorem bodyFixed_append {a b : List TInstr} (ha : BodyFixed a) (hb : BodyFixed b) :
    BodyFixed (a ++ b) where
  preorder := by rw [preorder_append, ha.preorder, hb.preorder]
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

theorem bodyFixed_of_forall : ∀ is : List TInstr, (∀ i ∈ is, BodyFixed [i]) → BodyFixed is
  | [], _ => bodyFixed_nil
  | i :: is, h =>
    bodyFixed_append (a := [i]) (h i (by simp))
      (bodyFixed_of_forall is fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem bodyFixed_localGet (x : TIdx) : BodyFixed [.localGet x] where
  preorder := rfl
  sugar := rfl
  check := rfl
  aliases := fun _ => rfl
  refFree := rfl
  ifFree := fun _ _ _ _ _ => rfl

theorem bodyFixed_localSet (x : TIdx) : BodyFixed [.localSet x] where
  preorder := rfl
  sugar := rfl
  check := rfl
  aliases := fun _ => rfl
  refFree := rfl
  ifFree := fun _ _ _ _ _ => rfl

theorem bodyFixed_localTee (x : TIdx) : BodyFixed [.localTee x] where
  preorder := rfl
  sugar := rfl
  check := rfl
  aliases := fun _ => rfl
  refFree := rfl
  ifFree := fun _ _ _ _ _ => rfl

theorem bodyFixed_globalGet (x : TIdx) : BodyFixed [.globalGet x] where
  preorder := rfl
  sugar := rfl
  check := rfl
  aliases := fun _ => rfl
  refFree := rfl
  ifFree := fun _ _ _ _ _ => rfl

theorem bodyFixed_const (k : TConst) : BodyFixed [.const k] where
  preorder := rfl
  sugar := rfl
  check := rfl
  aliases := fun _ => rfl
  refFree := rfl
  ifFree := fun _ _ _ _ _ => rfl

theorem bodyFixed_binOp (op : NumOp IntBinOp FloatBinOp) : BodyFixed [.binOp op] where
  preorder := rfl
  sugar := rfl
  check := rfl
  aliases := fun _ => rfl
  refFree := rfl
  ifFree := fun _ _ _ _ _ => rfl

/-! ## Header obligations (independent of the body) -/

theorem typesField_noIf (t : Silmaril.Wasm.IntType) : Wat.hasIfAnnotation (typesField t) = false :=
  rfl

theorem typesField_check (t : Silmaril.Wasm.IntType) :
    SugarExpand.check.checkField (typesField t) = .ok () := rfl

theorem typesField_sugar (t : Silmaril.Wasm.IntType) :
    SugarExpand.field (typesField t) = typesField t := rfl

theorem typesField_imports (t : Silmaril.Wasm.IntType) : Resolve.fieldImports (typesField t) = [] :=
  rfl

theorem typesField_aliases (t : Silmaril.Wasm.IntType) (ds : Aliases.Defs) :
    Aliases.field ds (typesField t) = .ok [typesField t] := by
  cases t <;>
    simp [typesField, Aliases.field, Aliases.subType, Aliases.funcType, Aliases.valType,
      Aliases.valTypeFuel, tval, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

theorem funcTypeUse_aliases (t : Silmaril.Wasm.IntType) (ds : Aliases.Defs) :
    Aliases.typeUse ds (funcTypeUse t) = .ok (funcTypeUse t) := by
  cases t <;>
    simp [funcTypeUse, Aliases.typeUse, Aliases.funcType, Aliases.valType, Aliases.valTypeFuel,
      tval, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

/-! ## The module: body facts plus header obligations -/

theorem noIf_oneFunc (t : Silmaril.Wasm.IntType) {body : List TInstr} (h : BodyFixed body) :
    (oneFuncLowered t body).fields.any Wat.hasIfAnnotation = false := by
  simp only [oneFuncLowered, List.any_cons, List.any_nil, typesField_noIf,
    h.ifFree, Bool.or_false]

theorem expandChecked_oneFunc (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : BodyFixed body) :
    SugarExpand.expandChecked (oneFuncLowered t body) = .ok (oneFuncLowered t body) := by
  simp only [SugarExpand.expandChecked, SugarExpand.check, oneFuncLowered,
    SugarExpand.check.checkFields, typesField_check, SugarExpand.check.checkField, h.check]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons,
    List.map_nil, typesField_sugar, SugarExpand.field, h.sugar]

theorem declareRefs_oneFunc (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : BodyFixed body) :
    Resolve.declareRefs (oneFuncLowered t body) = oneFuncLowered t body := by
  simp [Resolve.declareRefs, oneFuncLowered, Resolve.fieldImports, typesField, h.refFree]

theorem aliases_oneFunc (t : Silmaril.Wasm.IntType) {body : List TInstr} (h : BodyFixed body) :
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

/-- The whole pre-layout stage of `renderModule .plain`. -/
theorem preLayout_oneFunc (t : Silmaril.Wasm.IntType) {body : List TInstr} (h : BodyFixed body) :
    (do Aliases.expand (Resolve.declareRefs
        (← SugarExpand.expandChecked (oneFuncLowered t body)))) =
      .ok (oneFuncLowered t body) := by
  rw [expandChecked_oneFunc t h]
  show Aliases.expand (Resolve.declareRefs (oneFuncLowered t body)) = _
  rw [declareRefs_oneFunc t h, aliases_oneFunc t h]

/-! ## Two families -/

theorem treeLowered_eq (t : Silmaril.Wasm.IntType) (e : OpTree) :
    treeLowered t e = oneFuncLowered t (e.tcode t) := rfl

theorem ctreeLowered_eq (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ctreeLowered t c = oneFuncLowered t c.tcode := rfl

theorem bodyFixed_tcode (t : Silmaril.Wasm.IntType) : ∀ e : OpTree, BodyFixed (e.tcode t)
  | .param _ => bodyFixed_localGet _
  | .bin _ a b =>
    bodyFixed_append (bodyFixed_append (bodyFixed_tcode t a) (bodyFixed_tcode t b))
      (bodyFixed_binOp _)

theorem bodyFixed_ctcode {t : Silmaril.Wasm.IntType} : ∀ c : CTree t, BodyFixed c.tcode
  | .param _ => bodyFixed_localGet _
  | .lit _ => bodyFixed_const _
  | .bin _ a b =>
    bodyFixed_append (bodyFixed_append (bodyFixed_ctcode a) (bodyFixed_ctcode b))
      (bodyFixed_binOp _)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PreLayout
