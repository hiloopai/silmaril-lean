module

public import Silmaril.Formats.Feather.V1.Int32.Defs
import Silmaril.Formats.Feather.V1.Metadata.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V1.Int32

open Silmaril Silmaril.Formats.Feather.V1 Silmaril.Formats.Feather.V1.Int32

theorem readValues_eq (input : KBytes) (count : Nat) :
    ∀ position, readValues input position count = columnValues input position count := by
  induction count with
  | zero => intro position; rfl
  | succ count ih =>
    intro position
    simp only [readValues, columnValues, List.range_succ_eq_map, List.map_cons,
      List.map_map, ih]
    congr 1
    simp only [List.map_inj_left, List.mem_range]
    intro i _
    congr 1
    omega

theorem paddingZero_iff (input : KBytes) (start count : Nat) :
    paddingZero input start count = true ↔
      ∀ i, 4 * count ≤ i → i < paddedLength (4 * count) → input.read (start + i) 1 = 0 := by
  simp only [paddingZero, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h i lo hi
    have := h (i - 4 * count) (by omega)
    rwa [Nat.add_assoc, Nat.add_sub_cancel' lo] at this
  · intro h k hk
    rw [Nat.add_assoc]
    exact h _ (by omega) (by omega)

@[simp] theorem ensure_bind {α : Type} {condition : Bool} {error : ProfileError}
    {next : Unit → Except ProfileError α} :
    (ensure condition error >>= next) = if condition then next () else .error error := by
  cases condition <;> rfl

theorem checkColumn_ok_iff (input : KBytes) (limit numRows index cursor : Nat)
    (column : Column) (values : List Int) :
    checkColumn input limit numRows index cursor column = .ok values ↔
      ColumnWire input numRows cursor column values ∧
        cursor + paddedLength (4 * numRows) ≤ limit := by
  simp only [checkColumn, ensure_bind]
  constructor
  · intro h
    split at h <;> try contradiction
    rename_i hType
    split at h <;> try contradiction
    rename_i hEncoding
    split at h <;> try contradiction
    rename_i hNulls
    split at h <;> try contradiction
    rename_i hLength
    split at h <;> try contradiction
    rename_i hOffset
    split at h <;> try contradiction
    rename_i hTotal
    split at h <;> try contradiction
    rename_i hBound
    split at h <;> try contradiction
    rename_i hPadding
    simp only [pure, Except.pure, Except.ok.injEq] at h
    simp only [beq_iff_eq] at hType hEncoding hNulls hLength hTotal
    simp only [Bool.and_eq_true, beq_iff_eq] at hOffset
    simp only [decide_eq_true_eq] at hBound
    refine ⟨⟨hType, hEncoding, hNulls, hLength, hOffset.1, hOffset.2, hTotal,
      (paddingZero_iff _ _ _).mp hPadding, ?_⟩, ?_⟩
    · rw [← h, readValues_eq]
    · rw [← hTotal]; exact hBound
  · rintro ⟨wire, bound⟩
    have hPad := (paddingZero_iff input cursor numRows).mpr wire.padding
    simp [pure, Except.pure, wire.type, wire.encoding,
      wire.nullFree, wire.length, wire.offset, wire.aligned, wire.totalBytes, bound, hPad,
      wire.values, readValues_eq]

theorem columnsWire_le {input : KBytes} {numRows cursor stop : Nat} {columns : List Column}
    {values : List (List Int)} (wire : ColumnsWire input numRows cursor columns values stop) :
    cursor ≤ stop := by
  induction wire with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => omega

theorem checkColumns_ok_iff (input : KBytes) (limit numRows : Nat) (columns : List Column) :
    ∀ index cursor values,
      checkColumns input limit numRows index cursor columns = .ok values ↔
        ColumnsWire input numRows cursor columns values limit := by
  induction columns with
  | nil =>
    intro index cursor values
    constructor
    · intro h
      simp only [checkColumns] at h
      split at h
      · cases h; subst_vars; exact .nil _
      · contradiction
    · intro wire
      cases wire
      simp [checkColumns]
  | cons column columns ih =>
    intro index cursor values
    constructor
    · intro h
      simp only [checkColumns, bind, Except.bind, pure, Except.pure] at h
      split at h
      · contradiction
      rename_i first hFirst
      split at h
      · contradiction
      rename_i rest hRest
      cases h
      exact .cons ((checkColumn_ok_iff ..).mp hFirst).1 ((ih ..).mp hRest)
    · intro wire
      cases wire with
      | cons hColumn hRest =>
        have hFirst := (checkColumn_ok_iff input limit numRows index cursor column _).mpr
          ⟨hColumn, columnsWire_le hRest⟩
        have hTail := (ih (index + 1) _ _).mpr hRest
        simp [checkColumns, bind, Except.bind, pure, Except.pure, hFirst, hTail]

theorem readPlainInt32_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : Observation} (read : readPlainInt32 framing = .ok observation) :
    ∃ table columns, Wire framing table columns observation := by
  unfold readPlainInt32 at read
  simp only [bind, Except.bind, Except.mapError, ensure, pure, Except.pure] at read
  split at read
  · contradiction
  rename_i result table hTable
  split at hTable
  · contradiction
  rename_i table' hMeta
  cases hTable
  split at read <;> try contradiction
  rename_i hHeader
  split at read <;> try contradiction
  rename_i hNonempty
  split at read
  · contradiction
  rename_i columns hColumns
  cases read
  refine ⟨table, columns, (Metadata.readTableMetadata_ok_iff _ _).mp hMeta,
    by simpa using hHeader, ?_,
    (checkColumns_ok_iff ..).mp hColumns, rfl, rfl⟩
  intro hNil
  simp [hNil] at hNonempty

theorem readPlainInt32_complete {input : KBytes} {framing : LegacyFraming input}
    {table : Table} {columns : List (List Int)} {observation : Observation}
    (wire : Wire framing table columns observation) :
    readPlainInt32 framing = .ok observation := by
  have hColumns := (checkColumns_ok_iff input framing.metadataStart table.numRows
    table.columns 0 dataStart columns).mpr wire.layout
  have hNonempty : table.columns.isEmpty = false := by
    cases h : table.columns with
    | nil => exact absurd h wire.nonempty
    | cons _ _ => rfl
  cases observation with
  | mk fields rows =>
    simp [readPlainInt32, bind, Except.bind, Except.mapError, ensure, pure, Except.pure,
      (Metadata.readTableMetadata_ok_iff _ _).mpr wire.metadata, wire.headerPadding, hNonempty,
      hColumns]
    exact ⟨wire.fields.symm, wire.rows.symm⟩

end Silmaril.Proofs.Formats.Feather.V1.Int32
