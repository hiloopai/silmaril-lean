module

public import Silmaril.Languages.Starlark.Lists.Comparison.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.Comparison.Agreement
import Silmaril.Languages.Starlark.Lists.BinaryOrder.Thms
import Silmaril.Languages.Starlark.Lists.Comparison.Range.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.Comparison

open Silmaril.Languages
open Silmaril.Languages.Starlark (OrderOp)
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Comparison

theorem lexicographic_equal_prefix {α : Type} (op : OrderOp)
    (equal order : α → α → Except Error Bool) (xs ys leftTail rightTail : List α)
    (lengths : xs.length = ys.length)
    (prefixEqual : ∀ pair ∈ xs.zip ys, equal pair.1 pair.2 = .ok true) :
    lexicographic op equal order (xs ++ leftTail) (ys ++ rightTail) =
      lexicographic op equal order leftTail rightTail := by
  induction xs generalizing ys with
  | nil =>
    have empty : ys = [] := List.length_eq_zero_iff.mp lengths.symm
    subst ys
    rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at lengths
    | cons y ys =>
      have head := prefixEqual (x, y) (by simp)
      have tail : ∀ pair ∈ xs.zip ys, equal pair.1 pair.2 = .ok true :=
        fun pair member => prefixEqual pair (by simp [member])
      simpa [lexicographic, head] using ih ys (by simpa using lengths) tail

theorem lexicographic_iff {α : Type} (op : OrderOp)
    {equalRule orderRule : α → α → Except Error Bool → Prop}
    {equal order : α → α → Except Error Bool}
    (eqAgree : ∀ x y out, equalRule x y out ↔ equal x y = out)
    (orderAgree : ∀ x y out, orderRule x y out ↔ order x y = out)
    (xs ys : List α) (out : Except Error Bool) :
    Lexicographic op equalRule orderRule xs ys out ↔ lexicographic op equal order xs ys = out := by
  constructor
  · intro ran
    induction ran with
    | sameLength | shorter | longer => rfl
    | failed ran => simp [lexicographic, (eqAgree ..).mp ran]
    | firstDifference eqRan orderRan =>
      simpa [lexicographic, (eqAgree ..).mp eqRan] using (orderAgree ..).mp orderRan
    | continued ran _ ih => simpa [lexicographic, (eqAgree ..).mp ran] using ih
  · intro ran
    subst out
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact .sameLength
      | cons y ys => exact .shorter y ys
    | cons x xs ih =>
      cases ys with
      | nil => exact .longer x xs
      | cons y ys =>
        rw [lexicographic]
        cases checked : equal x y with
        | error error => exact .failed ((eqAgree ..).mpr checked)
        | ok flag =>
          cases flag with
          | false => exact .firstDifference ((eqAgree ..).mpr checked) ((orderAgree ..).mpr rfl)
          | true => exact .continued ((eqAgree ..).mpr checked) (ih ys)

theorem orderedAt_iff (heap : Heap) (op : OrderOp) (depth : Nat) (left right : Value)
    (out : Except Error Bool) :
    OrderedAt heap op depth left right out ↔ orderedAt heap op depth left right = out := by
  induction depth generalizing left right out with
  | zero => rfl
  | succ depth ih =>
    rw [OrderedAt, orderedAt]
    cases Pair.ofValues left right with
    | sequences kind a b =>
      cases readLeft : kind.elements heap a with
      | error error => simp [readLeft, bind, Except.bind]
      | ok xs =>
        cases readRight : kind.elements heap b with
        | error error => simp [readLeft, readRight, bind, Except.bind]
        | ok ys =>
          simpa only [readLeft, readRight, bind, Except.bind] using
            lexicographic_iff op (equalAt_iff heap depth) ih xs ys out
    | _ => rfl

private theorem bytesCarrier {value : Value} {payload : Array UInt8} (read : value.bytes? = some payload) :
    value = .bytes payload := by
  cases value <;> simp_all [Value.bytes?]

theorem binaryEquals_iff (left right : Value) (flag : Bool) :
    BinaryEquals left right flag ↔ binaryEquality? left right = some flag := by
  constructor
  · intro ran
    cases ran with
    | same h => simp [binaryEquality?, Value.bytes?, Array.toList_inj.mp h]
    | different h => simp [binaryEquality?, Value.bytes?, show _ ≠ _ from fun eq => h (Array.toList_inj.mpr eq)]
    | left h => unfold binaryEquality?; rw [h]; rfl
    | right h => unfold binaryEquality?; rw [h]; rfl
  · intro eq
    cases a : left.bytes? with
    | none =>
      cases b : right.bytes? with
      | none => simp [binaryEquality?, a, b] at eq
      | some payload =>
        simp [binaryEquality?, a, b] at eq
        subst flag
        rw [bytesCarrier b]
        exact .right a
    | some payload =>
      cases b : right.bytes? with
      | none =>
        simp [binaryEquality?, a, b] at eq
        subst flag
        rw [bytesCarrier a]
        exact .left b
      | some other =>
        rw [bytesCarrier a, bytesCarrier b]
        by_cases same : payload = other
        · simp [binaryEquality?, a, b, same] at eq
          subst flag; exact .same (Array.toList_inj.mpr same)
        · simp [binaryEquality?, a, b, same] at eq
          subst flag; exact .different (fun h => same (Array.toList_inj.mp h))

theorem equalOperands_iff (heap : Heap) (left right : Value) (out : Except Error Bool) :
    EqualOperands heap left right out ↔ equalOperands heap left right = out := by
  constructor
  · intro ran
    cases ran with
    | binary ran => simp [equalOperands, (binaryEquals_iff ..).mp ran]
    | rangeSame noBytes operands same => simp [equalOperands, noBytes, operands, (RangeValue.sequenceEquals_iff ..).mpr same]
    | @rangeDifferent a b noBytes operands different =>
      have no : a.sequenceEquals b = false := by
        simpa only [Bool.not_eq_true] using mt (RangeValue.sequenceEquals_iff a b).mp different
      simp [equalOperands, noBytes, operands, no]
    | other noBytes operands ran => simpa [equalOperands, noBytes, operands] using (equalAt_iff ..).mp ran
  · intro result
    cases bytes : binaryEquality? left right with
    | some flag =>
      simp [equalOperands, bytes] at result
      exact result ▸ .binary ((binaryEquals_iff ..).mpr bytes)
    | none =>
      cases operands : rangeOperands left right with
      | none => exact .other bytes operands ((equalAt_iff ..).mpr (by simpa [equalOperands, bytes, operands] using result))
      | some pair =>
        obtain ⟨a, b⟩ := pair
        cases same : a.sequenceEquals b with
        | false =>
          simp [equalOperands, bytes, operands, same] at result
          exact result ▸ .rangeDifferent bytes operands (by simp [← RangeValue.sequenceEquals_iff, same])
        | true =>
          simp [equalOperands, bytes, operands, same] at result
          exact result ▸ .rangeSame bytes operands ((RangeValue.sequenceEquals_iff ..).mp same)

private theorem binaryOrder_carriers {left right : Value} {a b : Array UInt8}
    (selected : binaryOrderOperands left right = some (a, b)) :
    left = .bytes a ∧ right = .bytes b := by
  cases left <;> cases right <;> simp_all [binaryOrderOperands]

theorem orderedOperands_iff (heap : Heap) (op : OrderOp) (left right : Value) (out : Except Error Bool) :
    OrderedOperands heap op left right out ↔ orderedOperands heap op left right = out := by
  constructor
  · intro ran
    cases ran with
    | binary order => simp [orderedOperands, binaryOrderOperands, (BinaryOrder.compares_iff ..).mp order]
    | other route ran => simpa [orderedOperands, route] using (orderedAt_iff ..).mp ran
  · intro ran
    subst out
    cases route : binaryOrderOperands left right with
    | none =>
      exact .other route ((orderedAt_iff ..).mpr (by simp [orderedOperands, route]))
    | some pair =>
      obtain ⟨a, b⟩ := pair
      obtain ⟨rfl, rfl⟩ := binaryOrder_carriers route
      exact .binary ((BinaryOrder.compares_iff a b _).mpr rfl)

theorem tests_iff_evaluate (heap : Heap) (left right : Value) (op : ComparisonOp)
    (out : Except Error Bool) :
    Tests heap left right op out ↔ evaluate heap op left right = out := by
  have eq := equalOperands_iff heap left right
  have mem := containsAt_iff heap defaultDepth left right
  constructor
  · intro runs
    cases runs with
    | eq runs => exact (eq _).mp runs
    | ne runs => simp only [evaluate, (eq _).mp runs]
    | mem runs => exact (mem _).mp runs
    | notMem runs => simp only [evaluate, (mem _).mp runs]
    | ordered ran => exact (orderedOperands_iff ..).mp ran
  · intro runs
    subst out
    cases op with
    | eq => exact .eq ((eq _).mpr rfl)
    | ne => exact .ne ((eq _).mpr rfl)
    | mem => exact .mem ((mem _).mpr rfl)
    | notMem => exact .notMem ((mem _).mpr rfl)
    | ordered op => exact .ordered ((orderedOperands_iff heap op left right _).mpr rfl)

end Silmaril.Proofs.Languages.Starlark.Lists.Comparison
