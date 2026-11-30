module

public import Silmaril.Formats.Sqlite.ResultInterop.Defs
import Silmaril.Formats.Relational.NamedTable.MixedIpc.Export.Thms
import Silmaril.Semantics.Relational.Table.Thms
import Init.Data.ByteArray.Bootstrap
import Init.Data.SInt.Lemmas

public section

namespace Silmaril.Proofs.Formats.Sqlite.ResultInterop

open Silmaril.Relational Silmaril.SQLite.Relational
open Silmaril.Formats.Arrow
open Silmaril.Formats.Relational.NamedTable.MixedIpc
open Silmaril.Formats.Sqlite.ResultInterop

private theorem integer_roundTrip {value : SqlValue} {slot : Option Int32}
    (ok : encodeInteger value = .ok slot) :
    (slot.map (SqlValue.integer ∘ Int32.toInt64)).getD .null = value := by
  cases value <;> simp [encodeInteger] at ok
  next => subst slot; rfl
  next x =>
    split at ok
    next fits => cases ok; exact congrArg SqlValue.integer fits
    next => cases ok

private theorem blob_roundTrip {value : SqlValue} {slot : Option (List UInt8)}
    (ok : encodeBlob value = .ok slot) :
    (slot.map (SqlValue.blob ∘ List.toByteArray)).getD .null = value := by
  cases value <;> simp [encodeBlob] at ok
  next => subst slot; rfl
  next bytes =>
    subst slot
    cases bytes
    rename_i data
    have exactBytes := List.toList_data_toByteArray (l := data.toList)
    exact congrArg (SqlValue.blob ∘ ByteArray.mk) (Array.toList_inj.mp exactBytes)

private theorem integer_encode_decode (slot : Option Int32) :
    encodeInteger ((slot.map (SqlValue.integer ∘ Int32.toInt64)).getD .null) = .ok slot := by
  cases slot <;> simp [encodeInteger]

theorem encodeInteger_ok_iff {value : SqlValue} {slot : Option Int32} :
    encodeInteger value = .ok slot ↔ (slot.map (SqlValue.integer ∘ Int32.toInt64)).getD .null = value :=
  ⟨integer_roundTrip, fun h => h ▸ integer_encode_decode slot⟩

private theorem blob_encode_decode (slot : Option (List UInt8)) :
    encodeBlob ((slot.map (SqlValue.blob ∘ List.toByteArray)).getD .null) = .ok slot := by
  cases slot <;> simp [encodeBlob]

theorem encodeRow_ok_iff {descriptor : Descriptor} {row : List SqlValue} {pair : Pair} :
    encodeRow descriptor row = .ok pair ↔ checkNulls descriptor pair = .ok () ∧
      decodeRow descriptor pair = row := by
  constructor
  · intro ok
    rcases row with _ | ⟨first, _ | ⟨second, _ | ⟨third, rest⟩⟩⟩ <;>
      simp [encodeRow] at ok
    cases order : descriptor.viewFirst <;>
      simp only [order, Bool.false_eq_true, ↓reduceIte] at ok
    · cases hi : encodeInteger first <;> cases hb : encodeBlob second <;>
        simp [hi, hb, bind, Except.bind] at ok
      rename_i integer blob
      cases hn : checkNulls descriptor (integer, blob) <;> simp [hn] at ok
      subst pair
      exact ⟨hn, by simp [decodeRow, order, integer_roundTrip hi, blob_roundTrip hb]⟩
    · cases hi : encodeInteger second <;> cases hb : encodeBlob first <;>
        simp [hi, hb, bind, Except.bind] at ok
      rename_i integer blob
      cases hn : checkNulls descriptor (integer, blob) <;> simp [hn] at ok
      subst pair
      exact ⟨hn, by simp [decodeRow, order, integer_roundTrip hi, blob_roundTrip hb]⟩
  · rintro ⟨nulls, rfl⟩
    rcases pair with ⟨integer, blob⟩
    cases order : descriptor.viewFirst <;>
      simp [decodeRow, encodeRow, order, integer_encode_decode, blob_encode_decode, nulls,
        bind, Except.bind, pure, Except.pure]

private theorem rowPair_row (descriptor : Descriptor) (pair : Pair) :
    Export.rowPair descriptor (descriptor.row pair) = pair := by
  cases descriptor with
  | mk order integer binary => cases order <;> cases pair <;> rfl

private theorem row_ok_iff (descriptor : Descriptor) (source : List SqlValue)
    (target : Scan.Row descriptor.schema Cell) :
    (encodeRow descriptor source).map descriptor.row = .ok target ↔
      checkNulls descriptor (Export.rowPair descriptor target) = .ok () ∧
      decodeRow descriptor (Export.rowPair descriptor target) = source := by
  constructor
  · intro ok
    cases h : encodeRow descriptor source with
    | error cause => simp [h, Except.map] at ok
    | ok pair =>
      simp [h, Except.map] at ok
      subst target
      simpa [rowPair_row] using encodeRow_ok_iff.mp h
  · intro ok
    rw [encodeRow_ok_iff.mpr ok]
    simp [Except.map, Export.row_rowPair]

private theorem cons_ok_iff {E A : Type} {head : Except E A} {tail : Except E (List A)}
    {row : A} {rows : List A} :
    (do let x ← head; let xs ← tail; pure (x :: xs)) = .ok (row :: rows) ↔
      head = .ok row ∧ tail = .ok rows := by
  cases head <;> cases tail <;> simp [bind, Except.bind, pure, Except.pure]

private theorem cons_ne_nil {E A : Type} (head : Except E A) (tail : Except E (List A)) :
    (do let x ← head; let xs ← tail; Except.ok (x :: xs)) ≠ .ok [] := by
  cases head <;> cases tail <;> simp [bind, Except.bind]

private theorem rows_ok_iff (descriptor : Descriptor) (source : List (List SqlValue))
    (table : Scan.Table descriptor.schema Cell) (start : Nat) :
    ((source.zipIdx start).mapM fun (row, i) =>
      ((encodeRow descriptor row).map descriptor.row).mapError (Error.row i)) = .ok table ↔
    ((table.zipIdx start).mapM fun (row, i) => do
      let pair := Export.rowPair descriptor row
      (checkNulls descriptor pair).mapError (Error.row i)
      return decodeRow descriptor pair) = .ok source := by
  induction source generalizing start table with
  | nil =>
    cases table with
    | nil => simp [pure, Except.pure]
    | cons row rows =>
      simp only [List.zipIdx_nil, List.mapM_nil, List.zipIdx_cons, List.mapM_cons]
      exact iff_of_false (by intro impossible; cases impossible) (cons_ne_nil _ _)
  | cons head tail ih =>
    cases table with
    | nil =>
      simp [List.zipIdx_cons, pure, Except.pure, cons_ne_nil]
    | cons row rows =>
      simp only [List.zipIdx_cons, List.mapM_cons, cons_ok_iff]
      refine and_congr ?_ (ih rows (start + 1))
      have left :
          ((encodeRow descriptor head).map descriptor.row).mapError (Error.row start) = .ok row ↔
          (encodeRow descriptor head).map descriptor.row = .ok row := by
        cases (encodeRow descriptor head).map descriptor.row <;> simp [Except.mapError]
      rw [left, row_ok_iff]
      cases checkNulls descriptor (Export.rowPair descriptor row) <;>
        simp [Except.mapError, bind, Except.bind, pure, Except.pure, eq_comm]

theorem toTable_ok_iff (descriptor : Descriptor) (source : List (List SqlValue))
    (table : Scan.Table descriptor.schema Cell) :
    toTable descriptor source = .ok table ↔ fromTable descriptor table = .ok source :=
  rows_ok_iff descriptor source table 0

theorem collect_toArrow {descriptor : Descriptor} {rows : List (List SqlValue)}
    {table : Scan.Table descriptor.schema Cell} (ok : toTable descriptor rows = .ok table) :
    (toArrow descriptor rows).collect = .ok ⟨⟨descriptor.schema, table⟩, .eos⟩ := by
  simp [toArrow, ok, Events.EventStream.collect, Events.Trace.collect, Events.Trace.rows, Except.map]

theorem fromArrow_toArrow {descriptor : Descriptor} {rows : List (List SqlValue)}
    {table : Scan.Table descriptor.schema Cell} (ok : toTable descriptor rows = .ok table) :
    fromArrow descriptor (toArrow descriptor rows) = .ok rows := by
  simp [fromArrow, collect_toArrow ok, Silmaril.Formats.Relational.NamedTable.schemaMatches,
    (toTable_ok_iff descriptor rows table).mp ok, Except.mapError]

end Silmaril.Proofs.Formats.Sqlite.ResultInterop
