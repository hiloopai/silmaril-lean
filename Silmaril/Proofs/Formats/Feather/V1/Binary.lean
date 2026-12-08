module

public import Silmaril.Formats.Feather.V1.Binary.Defs
import Silmaril.Formats.Feather.V1.Metadata.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V1.Binary

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.Binary

theorem bindOk {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem ensure_ok {condition : Prop} [Decidable condition] {error : ProfileError} {u : Unit} :
    Binary.ensure condition error = .ok u ↔ condition := by
  unfold Binary.ensure; split <;> simp_all

theorem checkOffsets_sound {input : KBytes} {array : PrimitiveArray} {start index : Nat}
    {u : Unit} (checked : checkOffsets input array start index = .ok u) :
    OffsetsWire input array start := by
  simp only [checkOffsets, bindOk, ensure_ok, exists_const, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at checked
  obtain ⟨signed, first, monotone⟩ := checked
  exact ⟨first, fun i h => signed i (by omega), monotone⟩

theorem checkText_sound {input : KBytes} {array : PrimitiveArray} {start index : Nat}
    {u : Unit} (checked : checkText input array start index = .ok u) :
    TextWire input array start := by
  simp only [checkText, ensure_ok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at checked
  intro textual i h valid
  rcases checked textual i h with invalid | ok
  · simp [invalid] at valid
  · exact ok

theorem checkColumn_sound {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : List (Option ByteArray)}
    (checked : Binary.checkColumn input numRows index cursor column = .ok cells) :
    Binary.ColumnWire input numRows cursor column cells := by
  simp only [Binary.checkColumn, bindOk, ensure_ok, exists_const] at checked
  obtain ⟨⟨variableType, encoding, length, offset, aligned, total, nulls⟩, u, offsets, v, text,
    hCells⟩ := checked
  simp only [pure, Except.pure, Except.ok.injEq] at hCells
  exact ⟨variableType, encoding, length, offset, aligned, total, checkOffsets_sound offsets,
    checkText_sound text, nulls, hCells.symm⟩

theorem checkColumns_sound {input : KBytes} {limit numRows : Nat} :
    ∀ {index cursor : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {cells : List (List (Option ByteArray))},
      Binary.checkColumns input limit numRows index cursor columns = .ok cells →
      Binary.ColumnsWire input numRows cursor columns cells limit := by
  intro index cursor columns
  induction columns generalizing index cursor with
  | nil =>
    intro cells checked
    simp only [Binary.checkColumns] at checked
    split at checked
    · cases checked; subst_vars; exact .nil _
    · contradiction
  | cons column columns ih =>
    intro cells checked
    simp only [Binary.checkColumns, bindOk, pure, Except.pure, Except.ok.injEq] at checked
    obtain ⟨first, hFirst, rest, hRest, rfl⟩ := checked
    exact .cons (checkColumn_sound hFirst) (ih hRest)

theorem readFile_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : List PhysicalColumn} (read : Binary.readFile framing = .ok observation) :
    ∃ table cells, Binary.Wire framing table cells observation := by
  simp only [Binary.readFile, bindOk, ensure_ok, exists_const, pure, Except.pure,
    Except.ok.injEq] at read
  obtain ⟨table, hTable, header, cells, hCells, rfl⟩ := read
  have hMeta : readTableMetadata framing = .ok table := by
    cases h : readTableMetadata framing <;> simp_all [Except.mapError]
  exact ⟨table, cells, (Metadata.readTableMetadata_ok_iff _ _).mp hMeta, header,
    checkColumns_sound hCells, rfl⟩

theorem first_column {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List (List (Option ByteArray))} {observation : List PhysicalColumn}
    {column : Silmaril.Formats.Feather.V1.Column}
    {columns : List Silmaril.Formats.Feather.V1.Column}
    (wire : Binary.Wire framing table cells observation)
    (first : table.columns = column :: columns) :
    readTableMetadata framing = .ok table ∧
      ∃ columnCells, Binary.ColumnWire input table.numRows Int32.dataStart column columnCells := by
  refine ⟨(Metadata.readTableMetadata_ok_iff _ _).mpr wire.metadata, ?_⟩
  have layout := wire.layout
  rw [first] at layout
  cases layout with
  | cons head _ => exact ⟨_, head⟩

/-- A `utf8` cell of the nullable PLAIN profile is the byte cell at the same
offsets, decoded with `String.fromUTF8?`. -/
theorem utf8_adapter {input : KBytes} {array : PrimitiveArray} {start index : Nat}
    (type : array.type = .utf8) :
    Plain.cellAt input array start index =
      (Binary.cellAt input array start index).bind
        fun bytes => (String.fromUTF8? bytes).map .utf8 := by
  unfold Plain.cellAt Binary.cellAt Binary.bytesAt Binary.offsetAt
  rw [type]
  simp only [Plain.utf8Cell]
  split <;> rfl

/-- The `utf8` obligations of the nullable PLAIN profile include the offset
and text obligations of this layer. -/
theorem of_utf8 {input : KBytes} {array : PrimitiveArray} {start : Nat}
    (type : array.type = .utf8) (wire : Plain.Utf8Wire input array start) :
    OffsetsWire input array start ∧ TextWire input array start := by
  have offset : ∀ i, Binary.offsetAt input array start i = Plain.offsetAt input array start i := by
    intro i; simp [Binary.offsetAt, Plain.offsetAt, type, offsetWidth]
  have bytes : ∀ i, Binary.bytesAt input array start i =
      (input.slice (Plain.dataStartOf array start + Plain.offsetAt input array start i)
        (Plain.offsetAt input array start (i + 1) -
          Plain.offsetAt input array start i)).toByteArray := by
    intro i; simp [Binary.bytesAt, offset, type, offsetWidth, Plain.dataStartOf]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [offset]; exact wire.first
  · intro i h; rw [offset, type]; exact wire.signed i h
  · intro i h; rw [offset, offset]; exact wire.monotone i h
  · intro _ i h valid
    rw [bytes]
    exact wire.text i h valid

end Silmaril.Proofs.Formats.Feather.V1.Binary
