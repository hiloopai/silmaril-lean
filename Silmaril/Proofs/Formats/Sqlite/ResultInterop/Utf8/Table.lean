module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Defs
import Silmaril.Formats.Sqlite.ResultInterop.Thms

public section

namespace Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8

open Silmaril.Relational Silmaril.SQLite.Relational
open Silmaril.Formats.Arrow hiding Error
open Silmaril.Formats.Arrow.MixedFlat.Events (Cell)
open Silmaril.Formats.Sqlite.ResultInterop.Utf8

private theorem utf8_bytes {bytes : ByteArray} {text : String}
    (decoded : String.fromUTF8? bytes = some text) : text.toUTF8 = bytes := by
  unfold String.fromUTF8? at decoded
  split at decoded <;> cases decoded
  rfl

private theorem encodeText_ok_iff {value : SqlValue} {slot : Option String} :
    encodeText value = .ok slot ↔ (slot.map (SqlValue.text ∘ Text.utf8)).getD .null = value := by
  constructor
  · intro ok
    cases value with
    | null => cases ok; rfl
    | text val =>
      rcases val with ⟨encoding, bytes⟩
      cases encoding <;> simp [encodeText] at ok
      case utf8 =>
        cases decoded : String.fromUTF8? bytes with
        | none => simp [decoded] at ok
        | some text =>
          simp [decoded] at ok
          subst slot
          exact congrArg (fun bytes => SqlValue.text ⟨.utf8, bytes⟩) (utf8_bytes decoded)
    | _ => simp [encodeText] at ok
  · rintro rfl
    cases slot with
    | none => rfl
    | some text => simp [encodeText, Text.utf8, String.fromUTF8?, text.isValidUTF8]

private theorem encodeTwo_ok_iff (descriptor : Descriptor) (first second : SqlValue) (pair : Pair) :
    encodeRow descriptor [first, second] = .ok pair ↔
      let cells := descriptor.arrange first second
      Formats.Sqlite.ResultInterop.encodeInteger cells.1 = .ok pair.1 ∧
      encodeText cells.2 = .ok pair.2 ∧ checkNulls descriptor pair = .ok () := by
  rcases pair with ⟨integer, text⟩
  cases hi : Formats.Sqlite.ResultInterop.encodeInteger (descriptor.arrange first second).1 <;>
    cases ht : encodeText (descriptor.arrange first second).2 <;>
    simp [encodeRow, hi, ht, Except.mapError, Bind.bind, Except.bind]
  rename_i integer' text'
  cases h : checkNulls descriptor (integer', text') <;>
    simp_all [Pure.pure, Except.pure] <;> grind

private theorem encodeRow_ok_iff (descriptor : Descriptor) (source : List SqlValue) (pair : Pair) :
    encodeRow descriptor source = .ok pair ↔
      checkNulls descriptor pair = .ok () ∧ sqliteRow descriptor pair = source := by
  rcases source with _ | ⟨first, _ | ⟨second, _ | ⟨third, rest⟩⟩⟩
  · simp [encodeRow, sqliteRow]
  · simp [encodeRow, sqliteRow]
  · rw [encodeTwo_ok_iff]
    dsimp only
    rw [Formats.Sqlite.ResultInterop.encodeInteger_ok_iff, encodeText_ok_iff]
    cases order : descriptor.textFirst <;>
      simp [sqliteRow, Descriptor.arrange, order, and_assoc, and_comm]
  · simp [encodeRow, sqliteRow]

private theorem readInt_ok_iff (cell : Option Cell) (slot : Option Int32) :
    readIntCell cell = .ok slot ↔ intCell slot = cell := by
  rcases cell with _ | (value | _ | _)
  · cases slot <;> simp [readIntCell, intCell]
  · cases value <;> cases slot <;> simp [readIntCell, intCell, eq_comm]
  · cases slot <;> simp [readIntCell, intCell]
  · cases slot <;> simp [readIntCell, intCell]

private theorem readText_ok_iff (cell : Option Cell) (slot : Option String) :
    readTextCell cell = .ok slot ↔ textCell slot = cell := by
  rcases cell with _ | (value | _ | _)
  · cases slot <;> simp [readTextCell, textCell]
  · cases value <;> cases slot <;> simp [readTextCell, textCell, eq_comm]
  · cases slot <;> simp [readTextCell, textCell]
  · cases slot <;> simp [readTextCell, textCell]

private theorem row_ext {descriptor : Descriptor} {a b : Row descriptor}
    (first : a (0 : Fin 2) = b (0 : Fin 2)) (second : a (1 : Fin 2) = b (1 : Fin 2)) : a = b := by
  funext i
  change Fin 2 at i
  have casesI : i = 0 ∨ i = 1 := by omega
  rcases casesI with rfl | rfl
  · exact first
  · exact second

@[local simp] private theorem row_zero (descriptor : Descriptor) (pair : Pair) :
    descriptor.row pair (0 : Fin 2) = (descriptor.arrange (intCell pair.1) (textCell pair.2)).1 := rfl

@[local simp] private theorem row_one (descriptor : Descriptor) (pair : Pair) :
    descriptor.row pair (1 : Fin 2) = (descriptor.arrange (intCell pair.1) (textCell pair.2)).2 := rfl

private theorem rowPair_ok_iff (descriptor : Descriptor) (row : Row descriptor) (pair : Pair) :
    rowPair descriptor row = .ok pair ↔ descriptor.row pair = row := by
  change (do
    let integer ← readIntCell (descriptor.arrange (row (0 : Fin 2)) (row (1 : Fin 2))).1
    let text ← readTextCell (descriptor.arrange (row (0 : Fin 2)) (row (1 : Fin 2))).2
    pure (integer, text)) = .ok pair ↔ _
  have slots : (do
    let integer ← readIntCell (descriptor.arrange (row (0 : Fin 2)) (row (1 : Fin 2))).1
    let text ← readTextCell (descriptor.arrange (row (0 : Fin 2)) (row (1 : Fin 2))).2
    pure (integer, text)) = .ok pair ↔
      intCell pair.1 = (descriptor.arrange (row (0 : Fin 2)) (row (1 : Fin 2))).1 ∧
      textCell pair.2 = (descriptor.arrange (row (0 : Fin 2)) (row (1 : Fin 2))).2 := by
    rw [← readInt_ok_iff, ← readText_ok_iff]
    rcases pair with ⟨integer, text⟩
    cases readIntCell (descriptor.arrange (row (0 : Fin 2)) (row (1 : Fin 2))).1 <;>
      cases readTextCell (descriptor.arrange (row (0 : Fin 2)) (row (1 : Fin 2))).2 <;>
      simp [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [slots]
  constructor
  · intro eq
    apply row_ext
    all_goals cases order : descriptor.textFirst <;> simp_all [Descriptor.arrange]
  · intro eq
    subst row
    cases order : descriptor.textFirst <;> simp [Descriptor.arrange, order]

private theorem rows_one_ok_iff (descriptor : Descriptor) (source : List SqlValue) (row : Row descriptor) :
    (encodeRow descriptor source).map descriptor.row = .ok row ↔ decodeRow descriptor row = .ok source := by
  constructor
  · intro ok
    cases eq : encodeRow descriptor source with
    | error cause => simp [eq, Except.map] at ok
    | ok pair =>
      have same : descriptor.row pair = row := by simpa [eq, Except.map] using ok
      obtain ⟨required, original⟩ := (encodeRow_ok_iff descriptor source pair).mp eq
      have unpacked := (rowPair_ok_iff descriptor row pair).mpr same
      simp [decodeRow, unpacked, required, original, Bind.bind, Except.bind, Pure.pure, Except.pure]
  · intro ok
    unfold decodeRow at ok
    cases unpacked : rowPair descriptor row with
    | error cause => simp [unpacked, Bind.bind, Except.bind] at ok
    | ok pair =>
      cases required : checkNulls descriptor pair with
      | error cause => simp [unpacked, required, Bind.bind, Except.bind] at ok
      | ok done =>
        have original : sqliteRow descriptor pair = source := by
          simpa [unpacked, required, Bind.bind, Except.bind, Pure.pure, Except.pure] using ok
        rw [(encodeRow_ok_iff descriptor source pair).mpr ⟨by cases done; exact required, original⟩]
        exact congrArg Except.ok ((rowPair_ok_iff descriptor row pair).mp unpacked)

private theorem indexed_inverse {α β ε : Type} (forward : α → Except ε β) (reverse : β → Except ε α)
    (inverse : ∀ a b, forward a = .ok b ↔ reverse b = .ok a)
    (tag : Nat → ε → Error) (source : List α) (table : List β) (index : Nat) :
    ((source.zipIdx index).mapM fun (a, i) => (forward a).mapError (tag i)) = .ok table ↔
    ((table.zipIdx index).mapM fun (b, i) => (reverse b).mapError (tag i)) = .ok source := by
  induction source generalizing table index with
  | nil =>
    cases table with
    | nil => simp [Pure.pure, Except.pure]
    | cons row rest =>
      simp only [List.zipIdx_nil, List.mapM_nil, List.zipIdx_cons, List.mapM_cons]
      cases reverse row <;> cases (rest.zipIdx (index + 1)).mapM (fun (r, i) => (reverse r).mapError (tag i)) <;>
        simp [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | cons row rest ih =>
    cases table with
    | nil =>
      simp only [List.zipIdx_nil, List.mapM_nil, List.zipIdx_cons, List.mapM_cons]
      cases forward row <;> cases (rest.zipIdx (index + 1)).mapM (fun (r, i) => (forward r).mapError (tag i)) <;>
        simp [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
    | cons target tail =>
      have unfoldCons {γ : Type} (head : Except Error γ) (rest : Except Error (List γ)) (x : γ) (xs : List γ) :
          (do let a ← head; let b ← rest; pure (a :: b)) = .ok (x :: xs) ↔ head = .ok x ∧ rest = .ok xs := by
        cases head <;> cases rest <;> simp [Bind.bind, Except.bind, Pure.pure, Except.pure]
      have untag {γ : Type} (value : Except ε γ) (x : γ) :
          value.mapError (tag index) = .ok x ↔ value = .ok x := by cases value <;> simp [Except.mapError]
      simp only [List.zipIdx_cons, List.mapM_cons, unfoldCons, untag, inverse, ih]

theorem toTable_ok_iff (descriptor : Descriptor) (source : List (List SqlValue)) (table : Table descriptor) :
    toTable descriptor source = .ok table ↔ fromTable descriptor table = .ok source :=
  indexed_inverse (fun row => (encodeRow descriptor row).map descriptor.row) (decodeRow descriptor)
    (rows_one_ok_iff descriptor) Error.row source table 0

theorem fromObservation_exact (descriptor : Descriptor) (source : List (List SqlValue))
    (table : Table descriptor) (converted : toTable descriptor source = .ok table) :
    fromObservation descriptor ⟨descriptor.schema, table⟩ = .ok source := by
  simp [fromObservation, Silmaril.Formats.Relational.NamedTable.schemaMatches,
    (toTable_ok_iff descriptor source table).mp converted, Except.mapError]

theorem fromObservation_ok_iff (descriptor : Descriptor) (observation : Observation)
    (source : List (List SqlValue)) :
    fromObservation descriptor observation = .ok source ↔
      ∃ table : Table descriptor, observation = ⟨descriptor.schema, table⟩ ∧
        toTable descriptor source = .ok table := by
  constructor
  · intro read
    rcases observation with ⟨schema, table⟩
    unfold fromObservation at read
    split at read
    · rename_i checked
      have same := (Formats.Relational.NamedTable.schemaMatches_eq_true_iff _ _).mp checked
      change schema = descriptor.schema at same
      subst schema
      cases restored : fromTable descriptor table with
      | error cause => simp [restored, Except.mapError] at read
      | ok rows =>
        have equal : rows = source := by simpa [restored, Except.mapError] using read
        exact ⟨table, rfl, (toTable_ok_iff descriptor source table).mpr (equal ▸ restored)⟩
    · cases read
  · rintro ⟨table, rfl, converted⟩
    exact fromObservation_exact descriptor source table converted

theorem collect_toArrow {descriptor : Descriptor} {source : List (List SqlValue)}
    {table : Table descriptor} (converted : toTable descriptor source = .ok table) :
    (toArrow descriptor source).collect = .ok ⟨⟨descriptor.schema, table⟩, .eos⟩ := by
  simp [toArrow, converted, Events.EventStream.collect, Events.Trace.collect, Events.Trace.rows, Except.map]

theorem fromArrow_toArrow {descriptor : Descriptor} {source : List (List SqlValue)}
    {table : Table descriptor} (converted : toTable descriptor source = .ok table) :
    fromArrow descriptor (toArrow descriptor source) = .ok source := by
  simp [fromArrow, collect_toArrow converted, fromObservation_exact descriptor source table converted, Except.mapError]

theorem fromArrow_observation {SourceError : Type} {descriptor : Descriptor} {stream : Stream SourceError}
    {source : List (List SqlValue)} (read : fromArrow descriptor stream = .ok source) :
    ∃ table : Table descriptor, stream.collect = .ok ⟨⟨descriptor.schema, table⟩, .eos⟩ ∧
      toTable descriptor source = .ok table := by
  unfold fromArrow at read
  cases collected : stream.collect with
  | error cause => simp [collected] at read
  | ok observation =>
    rcases observation with ⟨table, outcome⟩
    cases outcome <;> simp [collected] at read
    case eos =>
      have restored : fromObservation descriptor table = .ok source := by
        cases observed : fromObservation descriptor table <;> simp_all [Except.mapError]
      obtain ⟨rows, rfl, converted⟩ := (fromObservation_ok_iff descriptor table source).mp restored
      exact ⟨rows, rfl, converted⟩

end Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8
