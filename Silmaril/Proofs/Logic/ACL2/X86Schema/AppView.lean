module

public import Silmaril.Logic.ACL2.X86Schema.AppView.Defs
import Silmaril.Logic.ACL2.X86Schema.Thms
import Silmaril.Logic.ACL2.X86Run.Status.RecordThms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Schema.AppView

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Standard
open X86Run.Status Silmaril.Logic.ACL2.X86Schema.AppView

private theorem goodPart (p : FieldPredicates) (state : Object) :
    entriesP fieldRules p (toRecord (recordPrimitives fieldRules p) state).car = true := by
  unfold toRecord
  split
  next recognized =>
    cases state <;> simp_all only [recordP, Bool.and_eq_true, Bool.false_eq_true, Object.car,
      recordPrimitives]
  next => rfl

private theorem absent_before (p : FieldPredicates) (key entries : Object)
    (valid : entriesP fieldRules p entries = true)
    (earlier : ObjectOrder.before key entries.car.car = true) :
    hasKey key entries = false := by
  induction entries with
  | cons entry tail ihEntry ih =>
    clear ihEntry
    cases entry <;> simp only [entriesP, Bool.and_eq_true, Object.car, Object.nil,
      reduceCtorEq, decide_false, Bool.false_eq_true] at valid
    case cons k v =>
      change ObjectOrder.before key k = true at earlier
      have hne : k ≠ key := by
        intro eq
        subst k
        simp [ObjectOrder.before_irrefl] at earlier
      cases tail with
      | cons next rest =>
        have after := adjacent_before fieldRules p k v next rest (by
          simpa only [entriesP, Bool.and_eq_true, Object.car, Object.nil] using valid)
        have missing := ih valid.1.1.1 (ObjectOrder.before_trans earlier after)
        change (decide (k = key) || hasKey key (.cons next rest)) = false
        simp [hne, missing]
      | _ => simp [hasKey, Object.car, hne]
  | _ => rfl

private theorem entry_value (p : FieldPredicates) (value : Object)
    (typed : (fieldRule fieldRules Source.accessor.key.car).fieldType.accepts p value = true)
    (different : value ≠ (fieldRule fieldRules Source.accessor.key.car).fallback) :
    value = Object.nil := by
  change decide (value = Object.nil ∨ value = Object.truth) = true at typed
  change value ≠ Object.truth at different
  exact (of_decide_eq_true typed).resolve_right different

private theorem readEntries_projected (p : FieldPredicates) (entries : Object)
    (valid : entriesP fieldRules p entries = true) :
    readEntries (recordPrimitives fieldRules p) Source.accessor.key Source.accessor.fallback entries =
      Object.ofBool (!hasKey Source.accessor.key entries) := by
  induction entries with
  | cons entry tail ihEntry ih =>
    clear ihEntry
    cases entry <;> simp only [entriesP, Bool.and_eq_true, Object.car, Object.nil,
      reduceCtorEq, decide_false, Bool.false_eq_true] at valid
    case cons k v =>
      by_cases before : ObjectOrder.before Source.accessor.key k = true
      · have missing := absent_before p Source.accessor.key (.cons (.cons k v) tail) (by
          simpa only [entriesP, Bool.and_eq_true, Object.car, Object.nil] using valid) before
        simp only [readEntries, recordPrimitives, Object.car, before, ↓reduceIte, missing]
        rfl
      · by_cases same : Source.accessor.key = k
        · subst k
          have value := entry_value p v valid.1.1.2 (of_decide_eq_true valid.1.2)
          simp [readEntries, recordPrimitives, Object.car, Object.cdr, hasKey, value, Object.ofBool,
            ObjectOrder.before_irrefl]
        · simpa [readEntries, recordPrimitives, Object.car, hasKey, before, same, Ne.symm same]
            using ih valid.1.1.1
  | _ => rfl

theorem read_projected (persistent : Object) : read persistent = Object.ofBool (projectedBit persistent) :=
  readEntries_projected Tlb.recordFields _ (goodPart _ persistent)

theorem related_iff (foundation persistent : Object) :
    Related foundation persistent ↔ X86Schema.Source.appViewRead foundation = read persistent := by
  rw [X86Schema.appView_read, read_projected]
  rfl

end Silmaril.Proofs.Logic.ACL2.X86Schema.AppView
