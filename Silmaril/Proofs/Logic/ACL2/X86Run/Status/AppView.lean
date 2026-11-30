module

public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check
import Silmaril.Logic.ACL2.X86Run.Status.RecordThms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.Status.AppView

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Standard
open X86Run.Status X86Run.Status.AppView

private theorem ofBool_eq_nil (b : Bool) : Object.ofBool b = .nil ↔ b = false := by
  cases b <;> decide

private theorem equal_eq_nil (a b : Object) : a.equal b = .nil ↔ a ≠ b := by
  simp [Object.equal, ofBool_eq_nil]

private theorem not_eq_nil (a : Object) : a.logicalNot = .nil ↔ a ≠ .nil :=
  equal_eq_nil a .nil

private theorem not_ofBool (b : Bool) : (Object.ofBool b).logicalNot = Object.ofBool (!b) := by
  cases b <;> rfl

theorem appView_equation (x : Object) :
    appView x = eval Source.appViewFormals Source.appView (by decide) (fun _ => x) := rfl

theorem appViewA_equation (x : Object) :
    appView x = eval Source.appViewAFormals Source.appViewA (by decide) (fun _ => x) := rfl

theorem xr_equation (field index x : Object) :
    persistentRead field index x = eval Source.xrFormals Source.xr (by decide) ![field, index, x] := rfl

theorem get_equation (key x : Object) :
    get1 key (toRecord primitives x).car = eval Source.getFormals Source.get (by decide) ![key, x] := rfl

theorem toMtr_equation (x : Object) :
    toRecord primitives x = eval Source.toMtrFormals Source.toMtr (by decide) (fun _ => x) := by
  change (if recordP primitives x then x else .cons .nil x) =
    (if Object.ofBool (recordP primitives x) = .nil then .cons .nil x else x)
  cases recordP primitives x <;> rfl

theorem get1_equation (key entries : Object) :
    get1 key entries = eval Source.get1Formals Source.get1 (by decide) ![key, entries] := by
  change get1 key entries =
    (if (if Object.ofBool (!entries.consp) = .nil
        then Object.ofBool (ObjectOrder.before key entries.car.car)
        else Object.ofBool (!entries.consp)) = .nil then
      if key.equal entries.car.car = .nil then get1 key entries.cdr else entries.car.cdr
    else elemDefault key.car)
  cases entries with
  | cons entry tail =>
    cases h : ObjectOrder.before key entry.car <;>
      simp only [get1, readEntries, primitives, recordPrimitives, Object.car, Object.cdr, Object.consp,
        Bool.not_true, ofBool_eq_nil, equal_eq_nil, ↓reduceIte] <;>
      change (if ObjectOrder.before key entry.car = true then elemDefault key.car
        else if key = entry.car then entry.cdr else get1 key tail) =
        (if ObjectOrder.before key entry.car = false then
          if key ≠ entry.car then get1 key tail else entry.cdr else elemDefault key.car) <;>
      simp [h, ite_not]
  | _ => rfl

theorem recP_equation (x : Object) :
    Object.ofBool (recordP primitives x) =
      eval Source.recPFormals Source.recP (by decide) (fun _ => x) := by
  change Object.ofBool (recordP primitives x) = (if Object.ofBool x.consp = .nil then .nil else
    if Object.ofBool (entriesP fieldRules Tlb.recordFields x.car) = .nil then .nil else
    if x.car = .nil then .nil else (Object.ofBool (recordP primitives x.cdr)).logicalNot)
  cases x <;>
    simp [recordP, primitives, recordPrimitives, Object.consp, Object.car, Object.cdr, ofBool_eq_nil]
  next entries tail =>
    rw [not_ofBool]
    cases entriesP fieldRules Tlb.recordFields entries <;>
      by_cases h : entries = .nil <;> simp [h, Object.ofBool]

theorem recP1_equation (x : Object) :
    Object.ofBool (entriesP fieldRules Tlb.recordFields x) =
      eval Source.recP1Formals Source.recP1 (by decide) (fun _ => x) := by
  change Object.ofBool (entriesP fieldRules Tlb.recordFields x) =
    (if x.logicalNot = .nil then
      if Object.ofBool x.consp = .nil then .nil else
      if Object.ofBool x.car.consp = .nil then .nil else
      if Object.ofBool (entriesP fieldRules Tlb.recordFields x.cdr) = .nil then .nil else
      if elemP x.car.car.car x.car.cdr = .nil then .nil else
      if (x.car.cdr.equal (elemDefault x.car.car.car)).logicalNot = .nil then .nil else
      if x.cdr.logicalNot = .nil then Object.ofBool (ObjectOrder.before x.car.car x.cdr.car.car)
      else x.cdr.logicalNot
    else x.logicalNot)
  rw [entriesP_native]
  simp only [elemP, elemDefault, ofBool_eq_nil, not_eq_nil]
  by_cases hx : x = .nil
  · subst x
    rfl
  by_cases hc : x.consp && x.car.consp
  · have h : x.consp = true ∧ x.car.consp = true := by simpa only [Bool.and_eq_true] using hc
    simp only [hx, ↓reduceIte, h.1, h.2, Bool.true_eq_false]
    let rule := fieldRule fieldRules x.car.car.car
    change Object.ofBool (entriesP fieldRules Tlb.recordFields x.cdr &&
      rule.fieldType.accepts Tlb.recordFields x.car.cdr && decide (x.car.cdr ≠ rule.fallback) &&
      (if x.cdr = .nil then true else ObjectOrder.before x.car.car x.cdr.car.car)) = _
    by_cases ht : x.cdr = .nil <;> by_cases hv : x.car.cdr = rule.fallback <;>
      cases entriesP fieldRules Tlb.recordFields x.cdr <;>
      cases rule.fieldType.accepts Tlb.recordFields x.car.cdr <;>
      simp_all [Object.logicalNot, Object.equal, Object.ofBool, rule]
  · cases h : x.consp <;> cases h' : x.car.consp <;> simp_all [Object.ofBool]

private theorem fieldRule_fold {α : Type} (result : FieldRule → α) (rules : List FieldRule)
    (key : Object) :
    result (fieldRule rules key) = rules.foldr
      (fun rule rest => if key.eql rule.name = .nil then rest else result rule)
      (result ⟨key, .nil, .any⟩) := by
  induction rules with
  | nil => rfl
  | cons rule rules ih =>
    by_cases h : rule.name = key
    · simp [fieldRule, Object.eql, equal_eq_nil, h]
    · simpa [fieldRule, Object.eql, equal_eq_nil, h, Ne.symm h] using ih

theorem elemDefault_equation (key : Object) :
    elemDefault key = fieldRules.foldr
      (fun rule tail => if key.eql rule.name = .nil then tail else rule.fallback) .nil :=
  fieldRule_fold FieldRule.fallback fieldRules key

theorem elemP_equation (key value : Object) :
    elemP key value = fieldRules.foldr
      (fun rule tail => if key.eql rule.name = .nil then tail
        else Object.ofBool (rule.fieldType.accepts Tlb.recordFields value)) .truth :=
  fieldRule_fold (fun rule => Object.ofBool (rule.fieldType.accepts Tlb.recordFields value)) fieldRules key

theorem elemDefaultTop_equation (key : Object) :
    elemDefault key.car = eval Source.elemDefaultTopFormals Source.elemDefaultTop (by decide) (fun _ => key) := rfl

theorem elemPTop_equation (key value : Object) :
    elemP key.car value = eval Source.elemPTopFormals Source.elemPTop (by decide) ![key, value] := rfl

theorem boolFix_equation (value : Object) :
    Object.ofBool (decide (value ≠ .nil)) =
      eval Source.boolFixFormals Source.boolFix (by decide) (fun _ => value) := by
  change Object.ofBool (decide (value ≠ .nil)) = (if value = .nil then .nil else .truth)
  by_cases h : value = .nil <;> simp [Object.ofBool, h]

theorem ttyBufferP_equation (x : Object) :
    Object.ofBool (ttyBufferP x) = eval Source.ttyBufferPFormals Source.ttyBufferP
      (by decide) (fun _ => x) := by
  change Object.ofBool (ttyBufferP x) =
    (if x.logicalNot = .nil then
      if Object.ofBool x.consp = .nil then .nil
      else if Object.ofBool (unsignedByteP 8 x.car) = .nil then .nil
      else Object.ofBool (ttyBufferP x.cdr)
    else x.logicalNot)
  cases x with
  | cons head tail =>
    change Object.ofBool (unsignedByteP 8 head && ttyBufferP tail) =
      (if Object.ofBool (unsignedByteP 8 head) = .nil then .nil else Object.ofBool (ttyBufferP tail))
    cases unsignedByteP 8 head <;> rfl
  | _ => simp [ttyBufferP, Object.logicalNot, Object.equal, Object.ofBool, Object.consp]

theorem endp_equation (x : Object) :
    Object.ofBool (!x.consp) = eval Source.endpFormals Source.endp (by decide) (fun _ => x) := rfl

theorem before_equation (x y : Object) :
    Object.ofBool (ObjectOrder.before x y) = eval Source.beforeFormals Source.before (by decide) ![x, y] := by
  rw [ObjectOrder.before_native]
  change Object.ofBool (ObjectOrder.lexorder x y && decide (x ≠ y)) =
    (if Object.ofBool (ObjectOrder.lexorder x y) = .nil then .nil else (x.equal y).logicalNot)
  cases ObjectOrder.lexorder x y <;> by_cases h : x = y <;>
    simp [h, Object.ofBool, Object.equal, Object.logicalNot, show Object.truth ≠ Object.nil by decide]

end Silmaril.Proofs.Logic.ACL2.X86Run.Status.AppView
