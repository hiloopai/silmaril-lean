module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

public section

/-! # The field walkers: one-pass equations

`fieldInstrs` and `fieldTypeRefs` satisfy the equations that defined them as one-pass
recursive functions: a `moduleIf` is the walk of its then-fields followed by its
else-fields, any other field its own instructions (or type references). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.FieldWalk

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Target

mutual

theorem fieldInstrsRev_acc : ∀ (f : Text.ModuleField) (acc : List TInstr),
    fieldInstrsRev f acc = fieldInstrsRev f [] ++ acc
  | .moduleIf c th el, acc => by
    rw [fieldInstrsRev, fieldInstrsRev, fieldInstrsOpt_acc el, fieldInstrsList_acc th,
      fieldInstrsOpt_acc el (fieldInstrsListRev th []), List.append_assoc]
  | .types .., _ | .import_ .., _ | .importGroup1 .., _ | .importGroup2 .., _ | .func .., _ | .memory .., _ | .table .., _ | .tag .., _ | .global .., _ | .export .., _ | .start .., _ | .elem .., _ | .data .., _ | .stringGlobal .., _ | .featureAnnotation .., _ | .typeAlias .., _ => by
    simp only [fieldInstrsRev, List.reverseAux_eq, List.append_nil]

theorem fieldInstrsList_acc : ∀ (fs : List Text.ModuleField) (acc : List TInstr),
    fieldInstrsListRev fs acc = fieldInstrsListRev fs [] ++ acc
  | [], acc => rfl
  | f :: fs, acc => by
    rw [fieldInstrsListRev, fieldInstrsListRev, fieldInstrsList_acc fs, fieldInstrsRev_acc f,
      fieldInstrsList_acc fs (fieldInstrsRev f []), List.append_assoc]

theorem fieldInstrsOpt_acc : ∀ (o : Option (List Text.ModuleField)) (acc : List TInstr),
    fieldInstrsOptListRev o acc = fieldInstrsOptListRev o [] ++ acc
  | none, acc => rfl
  | some fs, acc => by rw [fieldInstrsOptListRev, fieldInstrsOptListRev, fieldInstrsList_acc fs]

end

theorem fieldInstrsList_reverse (fs : List Text.ModuleField) :
    (fieldInstrsListRev fs []).reverse = fs.flatMap fieldInstrs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [fieldInstrsListRev, fieldInstrsList_acc, List.reverse_append, ih, List.flatMap_cons]
    rfl

theorem fieldInstrs_moduleIf (c : Target.Text.Cond) (th : List Text.ModuleField)
    (el : Option (List Text.ModuleField)) :
    fieldInstrs (.moduleIf c th el) = th.flatMap fieldInstrs ++ ((el.map (·.flatMap fieldInstrs)).getD []) := by
  simp only [fieldInstrs, fieldInstrsRev]
  rw [fieldInstrsOpt_acc, List.reverse_append, fieldInstrsList_reverse]
  cases el with
  | none => rfl
  | some es => simp only [fieldInstrsOptListRev, fieldInstrsList_reverse, Option.map_some, Option.getD_some]

theorem fieldInstrs_of_leaf {f : Text.ModuleField} (h : ∀ c th el, f ≠ .moduleIf c th el) :
    fieldInstrs f = fieldInstrsLeaf f := by
  cases f
  case moduleIf c th el => exact absurd rfl (h c th el)
  all_goals simp [fieldInstrs, fieldInstrsRev, List.reverseAux_eq]

/-- The one-pass equation: a `moduleIf` walks its then-fields, then its else-fields; any
other field contributes `fieldInstrsLeaf`. -/
theorem fieldInstrs_eq (f : Text.ModuleField) :
    fieldInstrs f = match f with
      | .moduleIf _ th el => th.flatMap fieldInstrs ++ ((el.map (·.flatMap fieldInstrs)).getD [])
      | f => fieldInstrsLeaf f := by
  cases f
  case moduleIf c th el => exact fieldInstrs_moduleIf c th el
  all_goals exact fieldInstrs_of_leaf (by intro _ _ _ h; cases h)

mutual

theorem fieldTypeRefsRev_acc : ∀ (f : Text.ModuleField) (acc : List String),
    fieldTypeRefsRev f acc = fieldTypeRefsRev f [] ++ acc
  | .moduleIf c th el, acc => by
    rw [fieldTypeRefsRev, fieldTypeRefsRev, fieldTypeRefsOpt_acc el, fieldTypeRefsList_acc th,
      fieldTypeRefsOpt_acc el (fieldTypeRefsListRev th []), List.append_assoc]
  | .types .., _ | .import_ .., _ | .importGroup1 .., _ | .importGroup2 .., _ | .func .., _ | .memory .., _ | .table .., _ | .tag .., _ | .global .., _ | .export .., _ | .start .., _ | .elem .., _ | .data .., _ | .stringGlobal .., _ | .featureAnnotation .., _ | .typeAlias .., _ => by
    simp only [fieldTypeRefsRev, List.reverseAux_eq, List.append_nil]

theorem fieldTypeRefsList_acc : ∀ (fs : List Text.ModuleField) (acc : List String),
    fieldTypeRefsListRev fs acc = fieldTypeRefsListRev fs [] ++ acc
  | [], acc => rfl
  | f :: fs, acc => by
    rw [fieldTypeRefsListRev, fieldTypeRefsListRev, fieldTypeRefsList_acc fs, fieldTypeRefsRev_acc f,
      fieldTypeRefsList_acc fs (fieldTypeRefsRev f []), List.append_assoc]

theorem fieldTypeRefsOpt_acc : ∀ (o : Option (List Text.ModuleField)) (acc : List String),
    fieldTypeRefsOptListRev o acc = fieldTypeRefsOptListRev o [] ++ acc
  | none, acc => rfl
  | some fs, acc => by rw [fieldTypeRefsOptListRev, fieldTypeRefsOptListRev, fieldTypeRefsList_acc fs]

end

theorem fieldTypeRefsList_reverse (fs : List Text.ModuleField) :
    (fieldTypeRefsListRev fs []).reverse = fs.flatMap fieldTypeRefs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [fieldTypeRefsListRev, fieldTypeRefsList_acc, List.reverse_append, ih, List.flatMap_cons]
    rfl

theorem fieldTypeRefs_moduleIf (c : Target.Text.Cond) (th : List Text.ModuleField)
    (el : Option (List Text.ModuleField)) :
    fieldTypeRefs (.moduleIf c th el) = th.flatMap fieldTypeRefs ++ ((el.map (·.flatMap fieldTypeRefs)).getD []) := by
  simp only [fieldTypeRefs, fieldTypeRefsRev]
  rw [fieldTypeRefsOpt_acc, List.reverse_append, fieldTypeRefsList_reverse]
  cases el with
  | none => rfl
  | some es => simp only [fieldTypeRefsOptListRev, fieldTypeRefsList_reverse, Option.map_some, Option.getD_some]

theorem fieldTypeRefs_of_leaf {f : Text.ModuleField} (h : ∀ c th el, f ≠ .moduleIf c th el) :
    fieldTypeRefs f = fieldTypeRefsLeaf f := by
  cases f
  case moduleIf c th el => exact absurd rfl (h c th el)
  all_goals simp [fieldTypeRefs, fieldTypeRefsRev, List.reverseAux_eq]

/-- The one-pass equation: a `moduleIf` walks its then-fields, then its else-fields; any
other field contributes `fieldTypeRefsLeaf`. -/
theorem fieldTypeRefs_eq (f : Text.ModuleField) :
    fieldTypeRefs f = match f with
      | .moduleIf _ th el => th.flatMap fieldTypeRefs ++ ((el.map (·.flatMap fieldTypeRefs)).getD [])
      | f => fieldTypeRefsLeaf f := by
  cases f
  case moduleIf c th el => exact fieldTypeRefs_moduleIf c th el
  all_goals exact fieldTypeRefs_of_leaf (by intro _ _ _ h; cases h)

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.FieldWalk
