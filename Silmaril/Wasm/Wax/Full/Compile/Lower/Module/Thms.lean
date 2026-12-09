module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Flatten
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.FieldWalk

@[expose] public section

/-! # Module lowering: equations of the conditional flattenings and field walkers

`flattenConditionals` and `flattenSelected` are total, by mutual structural recursion
over the nested field lists. These are their checked equations:

* the one-pass `flatMap` equations that defined them before, so order and the
  missing-selection behaviour (a conditional the selection does not reach contributes
  nothing) are unchanged;
* distribution over `++`;
* the identity on a module without conditional fields, the case of the lowering's
  condition-free inputs.

The field walkers `fieldInstrs` and `fieldTypeRefs` are total in the same way; their
one-pass equations (`fieldInstrs_eq`, `fieldTypeRefs_eq`) say a `moduleIf` walks its
then-fields and then its else-fields, in syntax order, and any other field contributes
its own instructions (`fieldInstrsLeaf`) or type references (`fieldTypeRefsLeaf`).

Proofs are in `Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Flatten` and `…FieldWalk`.
-/

namespace Silmaril.Wasm.Wax.Full.Lower

/-- The guarded-field walker reduces on an empty list in the kernel. -/
theorem flattenGuarded_nil (guard : Guard) (next : Nat) :
    flattenGuarded [] guard next = ([], next) := rfl

/-- The guarded-field walker processes the head field before the tail and threads its counter. -/
theorem flattenGuarded_cons (f : Target.Text.ModuleField) (fs : List Target.Text.ModuleField)
    (guard : Guard) (next : Nat) :
    flattenGuarded (f :: fs) guard next =
      let (head, next) := flattenGuardedField f guard next
      let (tail, next) := flattenGuarded fs guard next
      (head ++ tail, next) := rfl

/-- The production field walker reduces on an empty field list in the kernel. -/
theorem lowerFields_nil (C : FieldCtx) (st : FieldState) :
    lowerFields C [] st = .ok st := rfl

/-- The production field walker lowers the head field, then threads its state into the tail. -/
theorem lowerFields_cons (C : FieldCtx) (f : Located (ModuleField Loc))
    (fs : List (Located (ModuleField Loc))) (st : FieldState) :
    lowerFields C (f :: fs) st = (lowerLocatedRec f st C).bind (lowerFields C fs) := by
  rfl

theorem flattenConditionals_eq (fs : List (Located (ModuleField Loc))) :
    flattenConditionals fs = fs.flatMap fun f => match f.desc with
      | .conditional _ th el =>
        flattenConditionals th.desc ++ ((el.map (flattenConditionals ·.desc)).getD [])
      | _ => [f] :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Flatten.flattenConditionals_eq fs

theorem flattenSelected_eq (sel : Selection) (fs : List (Located (ModuleField Loc))) :
    flattenSelected sel fs = fs.flatMap fun f => match f.desc with
      | .conditional _ th el => match sel f.loc with
        | some true => flattenSelected sel th.desc
        | some false => ((el.map (flattenSelected sel ·.desc)).getD [])
        | none => []
      | _ => [f] :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Flatten.flattenSelected_eq sel fs

theorem flattenConditionals_append (a b : List (Located (ModuleField Loc))) :
    flattenConditionals (a ++ b) = flattenConditionals a ++ flattenConditionals b :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Flatten.flattenConditionals_append a b

theorem flattenSelected_append (sel : Selection) (a b : List (Located (ModuleField Loc))) :
    flattenSelected sel (a ++ b) = flattenSelected sel a ++ flattenSelected sel b :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Flatten.flattenSelected_append sel a b

/-- On a module without conditional fields, flattening is the identity. -/
theorem flattenConditionals_of_hasConditionalField {m : Module Loc}
    (h : hasConditionalField m = false) : flattenConditionals m = m :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Flatten.flattenConditionals_of_hasConditionalField h

/-- On a module without conditional fields, every selection keeps every field. -/
theorem flattenSelected_of_hasConditionalField (sel : Selection) {m : Module Loc}
    (h : hasConditionalField m = false) : flattenSelected sel m = m :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Flatten.flattenSelected_of_hasConditionalField sel h

/-! ## Field walkers -/

theorem fieldInstrs_eq (f : Target.Text.ModuleField) :
    fieldInstrs f = match f with
      | .moduleIf _ th el => th.flatMap fieldInstrs ++ ((el.map (·.flatMap fieldInstrs)).getD [])
      | f => fieldInstrsLeaf f :=
  Proofs.Wasm.Wax.Full.Compile.Lower.FieldWalk.fieldInstrs_eq f

theorem fieldTypeRefs_eq (f : Target.Text.ModuleField) :
    fieldTypeRefs f = match f with
      | .moduleIf _ th el =>
        th.flatMap fieldTypeRefs ++ ((el.map (·.flatMap fieldTypeRefs)).getD [])
      | f => fieldTypeRefsLeaf f :=
  Proofs.Wasm.Wax.Full.Compile.Lower.FieldWalk.fieldTypeRefs_eq f

theorem fieldInstrs_moduleIf (c : Target.Text.Cond) (th : List Target.Text.ModuleField)
    (el : Option (List Target.Text.ModuleField)) :
    fieldInstrs (.moduleIf c th el) =
      th.flatMap fieldInstrs ++ ((el.map (·.flatMap fieldInstrs)).getD []) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.FieldWalk.fieldInstrs_moduleIf c th el

theorem fieldTypeRefs_moduleIf (c : Target.Text.Cond) (th : List Target.Text.ModuleField)
    (el : Option (List Target.Text.ModuleField)) :
    fieldTypeRefs (.moduleIf c th el) =
      th.flatMap fieldTypeRefs ++ ((el.map (·.flatMap fieldTypeRefs)).getD []) :=
  Proofs.Wasm.Wax.Full.Compile.Lower.FieldWalk.fieldTypeRefs_moduleIf c th el

/-- Any field other than a `moduleIf` contributes exactly its own instructions. -/
theorem fieldInstrs_of_leaf {f : Target.Text.ModuleField} (h : ∀ c th el, f ≠ .moduleIf c th el) :
    fieldInstrs f = fieldInstrsLeaf f :=
  Proofs.Wasm.Wax.Full.Compile.Lower.FieldWalk.fieldInstrs_of_leaf h

theorem fieldTypeRefs_of_leaf {f : Target.Text.ModuleField} (h : ∀ c th el, f ≠ .moduleIf c th el) :
    fieldTypeRefs f = fieldTypeRefsLeaf f :=
  Proofs.Wasm.Wax.Full.Compile.Lower.FieldWalk.fieldTypeRefs_of_leaf h

end Silmaril.Wasm.Wax.Full.Lower
