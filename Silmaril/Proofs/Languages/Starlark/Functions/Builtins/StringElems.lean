module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringElems.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Comparison.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration

theorem stringBytes_exact (text : String) : stringBytes text = text.toUTF8 := rfl

theorem stringByteElements_exact (text : String) :
    stringByteElements text = text.toUTF8.toList := rfl

theorem stringByteLength_eq_bytes (text : String) :
    stringByteLength text = text.utf8ByteSize := by
  exact String.size_toByteArray

theorem stringByteAt_exact (text : String) (index : Nat) :
    stringByteAt text index = (text.toUTF8.toList)[index]? := rfl

theorem stringByteElements_flatten (text : String) :
    List.flatten ((stringByteElements text).map (fun byte => [byte])) =
      stringByteElements text := by
  have flatten_singletons : ∀ bytes : List UInt8,
      List.flatten (bytes.map (fun byte => [byte])) = bytes := by
    intro bytes
    induction bytes with
    | nil => simp
    | cons byte bytes ih => simp [ih]
  exact flatten_singletons _

theorem ofStringBytes_observation (bytes : Array UInt8) :
    (Value.ofStringBytes bytes).stringBytes? = some bytes := by
  unfold Value.ofStringBytes
  split <;> rfl

private theorem element_iff (byte : UInt8) (value : Value) :
    StringElement byte value ↔ Value.ofStringBytes #[byte] = value := by
  constructor
  · intro element
    cases element with
    | text valid => simp [Value.ofStringBytes, valid]
    | raw invalid => simp [Value.ofStringBytes, invalid]
  · rintro rfl
    unfold Value.ofStringBytes
    split
    · exact .text ‹_›
    · exact .raw ‹_›

theorem stringElements_iff (bytes : List UInt8) (values : List Value) :
    StringElements bytes values ↔ bytes.map (fun byte => Value.ofStringBytes #[byte]) = values := by
  constructor
  · intro elements
    induction elements with
    | empty => rfl
    | next first _ ih => simp [(element_iff ..).mp first, ih]
  · rintro rfl
    induction bytes with
    | nil => exact .empty
    | cons byte _ ih => exact .next ((element_iff byte _).mpr rfl) ih

private theorem stringElemsCursor_yields (bytes : Array UInt8) (offset : Nat) :
    CursorCollects (.stringElems bytes offset)
      ((bytes.toList.drop offset).map fun byte => Value.ofStringBytes #[byte]) := by
  by_cases inBounds : offset < bytes.size
  · have inList : offset < bytes.toList.length := by simpa using inBounds
    rw [List.drop_eq_getElem_cons inList, List.map_cons, Array.getElem_toList]
    exact .next (by simp [Cursor.advance, inBounds]) (stringElemsCursor_yields bytes (offset + 1))
  · have exhausted : bytes.toList.length ≤ offset := by simpa using Nat.le_of_not_lt inBounds
    rw [List.drop_of_length_le exhausted, List.map_nil]
    exact .done (by simp [Cursor.advance, inBounds])
termination_by bytes.size - offset
decreasing_by omega

theorem stringElemsSuffix_iff (bytes : Array UInt8) (offset : Nat) (values : List Value) :
    StringElements (bytes.toList.drop offset) values ↔
      (Cursor.stringElems bytes offset).collect = values := by
  rw [stringElements_iff, (cursorCollects_iff_collect _ _).mp (stringElemsCursor_yields bytes offset)]

private theorem byteOrdinals_yield (bytes : Array UInt8) (offset : Nat) :
    CursorCollects (.stringElemOrds bytes offset)
      ((bytes.toList.drop offset).map fun byte => .scalar (.int byte.toNat)) := by
  by_cases inBounds : offset < bytes.size
  · have inList : offset < bytes.toList.length := by simpa using inBounds
    rw [List.drop_eq_getElem_cons inList, List.map_cons, Array.getElem_toList]
    exact .next (by simp [Cursor.advance, inBounds, byteOrdinal]) (byteOrdinals_yield bytes (offset + 1))
  · have exhausted : bytes.toList.length ≤ offset := by simpa using Nat.le_of_not_lt inBounds
    rw [List.drop_of_length_le exhausted, List.map_nil]
    exact .done (by simp [Cursor.advance, inBounds])
termination_by bytes.size - offset
decreasing_by omega

theorem byteOrdinalsSuffix_exact (bytes : Array UInt8) (offset : Nat) :
    (Cursor.stringElemOrds bytes offset).collect =
      (bytes.toList.drop offset).map (fun byte => .scalar (.int byte.toNat)) :=
  (cursorCollects_iff_collect ..).mp (byteOrdinals_yield bytes offset)

theorem readStringElemOrds_exact (state : State) (bytes : Array UInt8) (index : Value) :
    readIndex (.stringElemOrds bytes) index state =
      match normalizeIndex bytes.size index with
      | .error error => .error error state
      | .ok offset => .ok (.scalar (.int (bytes[offset.val]'(offset.isLt)).toNat)) state := by
  cases checked : normalizeIndex bytes.size index <;>
    simp [readIndex, checked, fromExcept, bind, Except.bind, pure, Except.pure, byteOrdinal] <;> rfl

theorem stringElements_observe {bytes : List UInt8} {values : List Value}
    (elements : StringElements bytes values) :
    values.map Value.stringBytes? = bytes.map (fun byte => some (#[byte] : Array UInt8)) := by
  induction elements with
  | empty => rfl
  | next first _ ih =>
    rw [← (element_iff ..).mp first]
    simp [ofStringBytes_observation, ih]

theorem rawString_ne_text_bytes (raw : RawString) (text : String) :
    raw.bytes ≠ text.toUTF8.data := by
  intro same
  exact raw.invalid (same ▸ text.isValidUTF8)

theorem rawString_key_eq_iff (state : State) (left right : RawString) :
    (state.keyOf (.rawString left) = state.keyOf (.rawString right)) ↔
      left.bytes = right.bytes := by
  cases left
  cases right
  simp [State.keyOf]

/-- Within the string type, language equality and canonical key equality both
observe the exact bytes, across either storage representation. -/
theorem stringEquality_observation (state : State) (depth : Nat) (left right : Value)
    (lhs rhs : Array UInt8) (observedLeft : left.stringBytes? = some lhs)
    (observedRight : right.stringBytes? = some rhs) :
    Comparison.equalAt state.heap (depth + 1) left right = .ok (decide (lhs = rhs)) ∧
      (state.keyOf left = state.keyOf right ↔ lhs = rhs) := by
  cases left <;> cases right <;> simp only [Value.stringBytes?, Option.some.injEq] at observedLeft observedRight
  all_goals try contradiction
  all_goals subst lhs; subst rhs
  · rename_i a b
    have bytesEq : a.toByteArray.data = b.toByteArray.data ↔ a = b := by
      constructor
      · intro same
        exact String.toByteArray_inj.mp (congrArg ByteArray.mk same)
      · rintro rfl
        rfl
    simp [Comparison.equalAt, Comparison.Pair.ofValues, State.keyOf, bytesEq]
  · rename_i a b
    have different : a.toByteArray.data ≠ b.bytes := Ne.symm (rawString_ne_text_bytes b a)
    simp [Comparison.equalAt, Comparison.Pair.ofValues, State.keyOf, different]
  · rename_i a b
    have different : a.bytes ≠ b.toByteArray.data := rawString_ne_text_bytes a b
    simp [Comparison.equalAt, Comparison.Pair.ofValues, State.keyOf, different]
  · simp [Comparison.equalAt, Comparison.Pair.ofValues, rawString_key_eq_iff]

theorem readStringElems_iff (state : State) (bytes : Array UInt8) (index : Value)
    (out : Outcome Value) :
    (match normalizeIndex bytes.size index with
      | .error error => out = .error error state
      | .ok offset => ∃ value, StringElement (bytes[offset.val]'(offset.isLt)) value ∧
          out = .ok value state) ↔ readIndex (.stringElems bytes) index state = out := by
  cases checked : normalizeIndex bytes.size index with
  | error =>
    simp only [readIndex, checked, bind, Except.bind, fromExcept]
    exact eq_comm
  | ok offset =>
    simp [readIndex, checked, bind, Except.bind, pure, Except.pure, fromExcept, EStateM.pure,
      element_iff, eq_comm]

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
