module

public import Silmaril.Formats.Feather.V1.Category.Defs
import Silmaril.Formats.Feather.V1.FlatBuffers.Thms
import Silmaril.Formats.Feather.V1.Metadata.Thms
import Silmaril.Proofs.Formats.Feather.V1.FlatBuffers
import Silmaril.Proofs.Formats.Feather.V1.Metadata
import Silmaril.Proofs.Formats.Feather.V1.Plain
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V1.Category

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.FlatBuffers Silmaril.Formats.Feather.V1.Category
open Silmaril.Proofs.Formats.Feather.V1.FlatBuffers (bind_ok pure_ok)

theorem requireSome_ok {α : Type} {value : Option α} {a : α} :
    requireSome value = .ok a ↔ value = some a := by
  cases value <;> simp [requireSome]

theorem checkCode_ok {condition : Bool} {error : Silmaril.Formats.Feather.V1.Error} {u : Unit} :
    checkCode condition error = .ok u ↔ condition = true := by
  cases condition <;> simp [checkCode]

theorem readCategory_sound {bytes : KBytes} {position : Nat} {metadata : Levels}
    (read : readCategory bytes position = .ok metadata) :
    ∃ table, table.start = position ∧ TableAt bytes table ∧ CategoryTable bytes table metadata := by
  simp only [readCategory, bind_ok, requireSome_ok, checkCode_ok, decide_eq_true_eq] at read
  obtain ⟨table, hTable, u, hShape, levelsRef, hRef, levelsPosition, hSome, levels, hLevels,
    code, hCode, u', hLe, hResult⟩ := read
  obtain ⟨rfl, wire⟩ := (readFBTable_ok_iff _ _ _).mp hTable
  have hStop := wire.objectBounds.2
  simp only [pure_ok] at hResult
  subst hResult hSome
  refine ⟨table, rfl, wire, Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mp hShape,
    ⟨levelsPosition, (reference_ok_iff _ _ _ _).mp hRef,
      (Metadata.readPrimitiveArray_ok_iff _ _ _).mp hLevels⟩,
    ⟨code, (scalar_ok_iff _ _ _ _ _ hStop).mp hCode, hLe, rfl⟩⟩

theorem readUnion_sound {bytes : KBytes} {table : FBTable} {kind : Kind}
    (wire : TableAt bytes table) (read : readUnion bytes table = .ok kind) :
    UnionWire bytes table kind := by
  have hStop := wire.objectBounds.2
  unfold readUnion at read
  split at read
  · contradiction
  · rename_i hSlot
    cases h : absent bytes table 3 with
    | error _ => simp [h, Except.map] at read
    | ok u =>
      simp only [h, Except.map, Except.ok.injEq] at read
      subst read
      have slot2 := (slot_ok_iff _ _ _ _ _).mp hSlot
      refine ⟨?_, (absent_ok_iff _ _ _).mp (by cases u; exact h)⟩
      exact .absent (Proofs.Formats.Feather.V1.FlatBuffers.slotAt_none_iff.mp slot2)
  · simp only [readCategoryUnion, bind_ok, checkCode_ok, decide_eq_true_eq, requireSome_ok,
      pure_ok] at read
    obtain ⟨tag, hTag, u, rfl, ref, hRef, position, rfl, metadata, hMetadata, rfl⟩ := read
    obtain ⟨category, start, categoryWire, fields⟩ := readCategory_sound hMetadata
    exact ⟨(scalar_ok_iff _ _ _ _ _ hStop).mp hTag, position, (reference_ok_iff _ _ _ _).mp hRef,
      category, start, categoryWire, fields⟩

theorem readColumnKind_sound {bytes : KBytes} {position : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {kind : Kind}
    (read : readColumnKind bytes position = .ok (column, kind)) :
    ColumnAt bytes position column kind := by
  simp only [readColumnKind, bind_ok, requireSome_ok, pure_ok] at read
  obtain ⟨table, hTable, u, hShape, readKind, hKind, ref, hRef, valuesPosition, rfl, name, hName,
    values, hValues, user, hUser, hResult⟩ := read
  obtain ⟨rfl, wire⟩ := (readFBTable_ok_iff _ _ _).mp hTable
  simp only [Prod.mk.injEq] at hResult
  obtain ⟨rfl, rfl⟩ := hResult
  exact ⟨table, rfl, wire, Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mp hShape,
    readUnion_sound wire hKind,
    ⟨valuesPosition, (reference_ok_iff _ _ _ _).mp hRef,
      (Metadata.readPrimitiveArray_ok_iff _ _ _).mp hValues⟩,
    (optionalString_ok_iff _ _ _ _).mp hName, (optionalString_ok_iff _ _ _ _).mp hUser⟩

theorem readColumnKinds_sound (bytes : KBytes) (first : Nat) :
    ∀ count index pairs, readColumnKinds bytes first index count = .ok pairs →
      pairs.length = count ∧ ∀ k (h : k < pairs.length), ∃ target,
        UOffset bytes (first + 4 * (index + k)) target ∧
          ColumnAt bytes target pairs[k].1 pairs[k].2 := by
  intro count
  induction count with
  | zero =>
    intro index pairs read
    simp only [readColumnKinds, Except.ok.injEq] at read
    subst read; exact ⟨rfl, fun k h => absurd h (Nat.not_lt_zero _)⟩
  | succ count ih =>
    intro index pairs read
    simp only [readColumnKinds, bind_ok, pure_ok] at read
    obtain ⟨target, hTarget, ⟨column, kind⟩, hColumn, rest, hRest, rfl⟩ := read
    obtain ⟨hLength, hElems⟩ := ih (index + 1) rest hRest
    refine ⟨by simp [hLength], ?_⟩
    intro k hk
    cases k with
    | zero =>
      refine ⟨target, ?_, readColumnKind_sound hColumn⟩
      have : first + 4 * (index + 0) = first + index * 4 := by omega
      rw [this]; exact (target_ok_iff _ _ _).mp hTarget
    | succ k =>
      obtain ⟨target', hTarget', hColumn'⟩ := hElems k (by simp at hk; omega)
      refine ⟨target', ?_, by simpa using hColumn'⟩
      have : first + 4 * (index + (k + 1)) = first + 4 * (index + 1 + k) := by omega
      rw [this]; exact hTarget'

theorem readMetadata_sound {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Kind} (read : readMetadata framing = .ok (table, kinds)) :
    Category.MetadataAt framing table kinds := by
  simp only [readMetadata, bind_ok, checkCode_ok, decide_eq_true_eq, pure_ok] at read
  obtain ⟨root, hRoot, fb, hTable, u, hShape, version, hVersion, u', hSupported,
    ⟨first, count⟩, hVector, description, hDescription, numRows, hNumRows, pairs, hPairs,
    metadata, hMetadata, hResult⟩ := read
  obtain ⟨rfl, wire⟩ := (readFBTable_ok_iff _ _ _).mp hTable
  have hStop := wire.objectBounds.2
  simp only [Prod.mk.injEq] at hResult
  obtain ⟨rfl, rfl⟩ := hResult
  obtain ⟨hLength, hElems⟩ := readColumnKinds_sound _ _ _ _ _ hPairs
  refine ⟨fb, (target_ok_iff _ _ _).mp hRoot, wire,
    Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mp hShape,
    (signedScalar_ok_iff _ _ _ _ _ hStop).mp hVersion, hSupported, ⟨first, ?_, ?_⟩,
    (optionalString_ok_iff _ _ _ _).mp hDescription,
    (signedScalar_ok_iff _ _ _ _ _ hStop).mp hNumRows,
    (optionalString_ok_iff _ _ _ _).mp hMetadata⟩
  · simp only [List.length_map, hLength]; exact (vector_ok_iff _ _ _ _ _ _).mp hVector
  · refine ⟨by simp, ?_⟩
    intro k h h'
    obtain ⟨target, hTarget, hColumn⟩ := hElems k (by simpa using h)
    exact ⟨target, by simpa using hTarget, by simpa using hColumn⟩

theorem bindOk {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem pureOk {ε α : Type} {a b : α} : ((pure a : Except ε α) = .ok b) ↔ a = b := by
  simp [pure, Except.pure]

theorem ensure_ok {condition : Prop} [Decidable condition] {error : ProfileError} {u : Unit} :
    Category.ensure condition error = .ok u ↔ condition := by
  unfold Category.ensure; split <;> simp_all

theorem mapError_ok {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

theorem checkCategoryColumn_sound {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {metadata : Levels}
    {cells : List (Option Value)}
    (checked : checkCategoryColumn input numRows index cursor column metadata = .ok cells) :
    CategoryColumnWire input numRows cursor column metadata cells := by
  simp only [checkCategoryColumn, bindOk, ensure_ok, mapError_ok, exists_const,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_true_eq, pureOk] at checked
  obtain ⟨⟨type, encoding, length, offset, aligned, total, nulls⟩, indices,
    ⟨levelsType, levelsEncoding, levelsNulls, levelsOffset, levelsTotal⟩, u, utf8, hCells⟩ :=
    checked
  refine ⟨type, encoding, length, offset, aligned, total, nulls, ?_, levelsType, levelsEncoding,
    levelsNulls, levelsOffset, levelsTotal,
    Proofs.Formats.Feather.V1.Plain.checkUtf8_sound utf8, hCells.symm⟩
  intro i h valid
  rcases indices i h with invalid | ok
  · simp [invalid] at valid
  · exact ok

theorem checkColumnKind_sound {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {kind : Kind} {cells : List (Option Value)}
    (checked : checkColumnKind input numRows index cursor column kind = .ok cells) :
    Category.ColumnWire input numRows cursor column kind cells := by
  cases kind with
  | plain =>
    exact Proofs.Formats.Feather.V1.Plain.checkColumn_sound (mapError_ok.mp checked)
  | category metadata => exact checkCategoryColumn_sound checked

theorem checkColumns_sound {input : KBytes} {limit numRows : Nat} :
    ∀ {index cursor : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {kinds : List Kind} {cells : List (List (Option Value))},
      Category.checkColumns input limit numRows index cursor columns kinds = .ok cells →
      Category.ColumnsWire input numRows cursor columns kinds cells limit := by
  intro index cursor columns
  induction columns generalizing index cursor with
  | nil =>
    intro kinds cells checked
    cases kinds with
    | nil =>
      simp only [Category.checkColumns] at checked
      split at checked
      · cases checked; subst_vars; exact .nil _
      · contradiction
    | cons _ _ => simp [Category.checkColumns] at checked
  | cons column columns ih =>
    intro kinds cells checked
    cases kinds with
    | nil => simp [Category.checkColumns] at checked
    | cons kind kinds =>
      simp only [Category.checkColumns, bindOk, pureOk] at checked
      obtain ⟨first, hFirst, rest, hRest, rfl⟩ := checked
      exact .cons (checkColumnKind_sound hFirst) (ih hRest)

theorem readFile_sound {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Kind} {observation : Silmaril.Formats.Feather.V2.FlatTable}
    (read : Category.readFile framing = .ok (table, kinds, observation)) :
    ∃ columns, Category.Wire framing table kinds columns observation := by
  simp only [Category.readFile, bindOk, mapError_ok, ensure_ok, exists_const, pureOk] at read
  obtain ⟨⟨table', kinds'⟩, hMeta, header, columns, hColumns, hResult⟩ := read
  simp only [Prod.mk.injEq] at hResult
  obtain ⟨rfl, rfl, rfl⟩ := hResult
  exact ⟨columns, readMetadata_sound hMeta, header, checkColumns_sound hColumns, rfl, rfl⟩

end Silmaril.Proofs.Formats.Feather.V1.Category
