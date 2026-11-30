module

public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.Status.RecordUpdate

open Silmaril.Logic.ACL2.Standard
open Silmaril.Logic.ACL2.X86Run.Status
open AppView

private theorem ofBool_eq_nil (b : Bool) : Object.ofBool b = .nil ↔ b = false := by
  cases b <;> decide

private theorem equal_eq_nil (a b : Object) : a.equal b = .nil ↔ a ≠ b := by
  simp [Object.equal, ofBool_eq_nil]

theorem setEntries_equation (key value entries : Object) :
    setEntries primitives key (elemDefault key.car) value entries =
      eval BooleanReaders.Source.setEntriesFormals BooleanReaders.Source.setEntries
        (by decide) ![key, value, entries] := by
  let fallback := elemDefault key.car
  change setEntries primitives key fallback value entries =
    (if (if Object.ofBool (!entries.consp) = .nil
        then Object.ofBool (ObjectOrder.before key entries.car.car)
        else Object.ofBool (!entries.consp)) = .nil then
      if key.equal entries.car.car = .nil then
        .cons entries.car (setEntries primitives key fallback value entries.cdr)
      else if value.equal fallback = .nil then .cons (.cons key value) entries.cdr else entries.cdr
    else if value.equal fallback = .nil then .cons (.cons key value) entries else entries)
  simp only [equal_eq_nil]
  cases entries with
  | cons entry tail =>
    change (if ObjectOrder.before key entry.car = true then
          if value = fallback then .cons entry tail else .cons (.cons key value) (.cons entry tail)
        else if key = entry.car then
          if value = fallback then tail else .cons (.cons key value) tail
        else .cons entry (setEntries primitives key fallback value tail)) =
      (if Object.ofBool (ObjectOrder.before key entry.car) = .nil then
        if key ≠ entry.car then .cons entry (setEntries primitives key fallback value tail)
        else if value ≠ fallback then .cons (.cons key value) tail else tail
      else if value ≠ fallback then .cons (.cons key value) (.cons entry tail) else .cons entry tail)
    cases ObjectOrder.before key entry.car <;> simp [ofBool_eq_nil, ite_not]
  | _ => simp [setEntries, Object.consp, ofBool_eq_nil, ite_not]

end Silmaril.Proofs.Logic.ACL2.X86Run.Status.RecordUpdate
