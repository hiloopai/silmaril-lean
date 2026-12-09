module

public import Silmaril.Formats.Feather.V1.Metadata.Defs
import Silmaril.Formats.Feather.V1.FlatBuffers.Thms
import Silmaril.Proofs.Formats.Feather.V1.FlatBuffers
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V1.Metadata

open Silmaril Silmaril.Formats.Feather.V1 Silmaril.Formats.Feather.V1.FlatBuffers
open Silmaril.Formats.Feather.V1.Metadata
open Silmaril.Proofs.Formats.Feather.V1.FlatBuffers (bind_ok pure_ok uint_ok)

theorem tableShape_ok_iff {table : FBTable} {maxSlots : Nat} {u : Unit} :
    tableShape table maxSlots = .ok u ↔ table.slots ≤ maxSlots := by
  unfold tableShape; split <;> simp_all

theorem throw_ne_ok {α : Type} {e : Error} {a : α} :
    (throw e : Except Error α) ≠ .ok a := by
  simp [throw, throwThe, MonadExceptOf.throw]

theorem decodeType_ok_iff {code : Nat} {type : ValueType} :
    decodeType code = .ok type ↔ typeOfCode code = some type := by
  unfold decodeType typeOfCode
  split <;> simp_all [pure_ok, throw_ne_ok]

theorem decodeEncoding_ok_iff {code : Nat} {encoding : Encoding} :
    decodeEncoding code = .ok encoding ↔ encodingOfCode code = some encoding := by
  unfold decodeEncoding encodingOfCode
  split <;> simp_all [pure_ok, throw_ne_ok]

theorem readPrimitiveArray_ok_iff (bytes : KBytes) (position : Nat) (array : PrimitiveArray) :
    readPrimitiveArray bytes position = .ok array ↔ PrimitiveArrayAt bytes position array := by
  simp only [readPrimitiveArray, bind_ok, readFBTable_ok_iff, tableShape_ok_iff, exists_const]
  constructor
  · rintro ⟨table, ⟨rfl, wire⟩, hShape, typeCode, hTypeCode, encodingCode, hEncodingCode,
      type, hType, encoding, hEncoding, offset, hOffset, length, hLength, nullCount, hNull,
      totalBytes, hTotal, hArray⟩
    have hStop := wire.objectBounds.2
    simp only [pure_ok] at hArray
    subst hArray
    have hTypeOf := decodeType_ok_iff.mp hType
    have hEncodingOf := decodeEncoding_ok_iff.mp hEncoding
    exact ⟨table, rfl, wire, hShape,
      ⟨typeCode, (scalar_ok_iff _ _ _ _ _ hStop).mp hTypeCode, hTypeOf⟩,
      ⟨encodingCode, (scalar_ok_iff _ _ _ _ _ hStop).mp hEncodingCode, hEncodingOf⟩,
      (signedScalar_ok_iff _ _ _ _ _ hStop).mp hOffset,
      (signedScalar_ok_iff _ _ _ _ _ hStop).mp hLength,
      (signedScalar_ok_iff _ _ _ _ _ hStop).mp hNull,
      (signedScalar_ok_iff _ _ _ _ _ hStop).mp hTotal⟩
  · rintro ⟨table, rfl, wire, fields⟩
    have hStop := wire.objectBounds.2
    obtain ⟨typeCode, hTypeCode, hTypeOf⟩ := fields.type
    obtain ⟨encodingCode, hEncodingCode, hEncodingOf⟩ := fields.encoding
    refine ⟨table, ⟨rfl, wire⟩, fields.shape, typeCode,
      (scalar_ok_iff _ _ _ _ _ hStop).mpr hTypeCode, encodingCode,
      (scalar_ok_iff _ _ _ _ _ hStop).mpr hEncodingCode, array.type, ?_, array.encoding, ?_,
      array.offset, (signedScalar_ok_iff _ _ _ _ _ hStop).mpr fields.offset,
      array.length, (signedScalar_ok_iff _ _ _ _ _ hStop).mpr fields.length,
      array.nullCount, (signedScalar_ok_iff _ _ _ _ _ hStop).mpr fields.nullCount,
      array.totalBytes, (signedScalar_ok_iff _ _ _ _ _ hStop).mpr fields.totalBytes, rfl⟩
    · exact decodeType_ok_iff.mpr hTypeOf
    · exact decodeEncoding_ok_iff.mpr hEncodingOf

theorem absent_ok {bytes : KBytes} {table : FBTable} {index : Nat} {u : Unit} :
    absent bytes table index = .ok u ↔ FieldAbsent bytes table index := by
  cases u; exact absent_ok_iff bytes table index

theorem readColumn_ok_iff (bytes : KBytes) (position : Nat) (column : Column) :
    readColumn bytes position = .ok column ↔ ColumnAt bytes position column := by
  simp only [readColumn, bind_ok, readFBTable_ok_iff, tableShape_ok_iff, absent_ok,
    reference_ok_iff, exists_const]
  constructor
  · rintro ⟨table, ⟨rfl, wire⟩, hShape, hType, hMeta, (_ | values), hRef, h⟩
    · exact absurd h throw_ne_ok
    · simp only [bind_ok, optionalString_ok_iff, readPrimitiveArray_ok_iff, pure_ok] at h
      obtain ⟨name, hName, array, hArray, user, hUser, rfl⟩ := h
      exact ⟨table, rfl, wire, hShape, hType, hMeta, ⟨values, hRef, hArray⟩, hName, hUser⟩
  · rintro ⟨table, rfl, wire, fields⟩
    obtain ⟨values, hRef, hArray⟩ := fields.values
    refine ⟨table, ⟨rfl, wire⟩, fields.shape, fields.metadataTypeAbsent, fields.metadataAbsent,
      some values, hRef, ?_⟩
    simp only [bind_ok, optionalString_ok_iff, readPrimitiveArray_ok_iff, pure_ok]
    exact ⟨_, fields.name, _, hArray, _, fields.userMetadata, rfl⟩

theorem readColumns_ok_iff (bytes : KBytes) (first : Nat) :
    ∀ count index columns, readColumns bytes first index count = .ok columns ↔
      columns.length = count ∧ ∀ k (h : k < columns.length), ∃ target,
        UOffset bytes (first + 4 * (index + k)) target ∧ ColumnAt bytes target columns[k] := by
  intro count
  induction count with
  | zero =>
    intro index columns
    simp only [readColumns, pure_ok]
    constructor
    · rintro rfl; exact ⟨rfl, fun k h => absurd h (Nat.not_lt_zero _)⟩
    · rintro ⟨h, -⟩; exact (List.eq_nil_of_length_eq_zero h).symm
  | succ count ih =>
    intro index columns
    simp only [readColumns, bind_ok, pure_ok, target_ok_iff, readColumn_ok_iff]
    constructor
    · rintro ⟨target, hTarget, column, hColumn, rest, hRest, rfl⟩
      obtain ⟨hLength, hElems⟩ := (ih (index + 1) rest).mp hRest
      refine ⟨by simp [hLength], ?_⟩
      intro k hk
      cases k with
      | zero =>
        refine ⟨target, ?_, hColumn⟩
        have : first + 4 * (index + 0) = first + index * 4 := by omega
        rw [this]; exact hTarget
      | succ k =>
        obtain ⟨target', hTarget', hColumn'⟩ := hElems k (by simp at hk; omega)
        refine ⟨target', ?_, by simpa using hColumn'⟩
        have : first + 4 * (index + (k + 1)) = first + 4 * (index + 1 + k) := by omega
        rw [this]; exact hTarget'
    · rintro ⟨hLength, hElems⟩
      cases columns with
      | nil => simp at hLength
      | cons column rest =>
        obtain ⟨target, hTarget, hColumn⟩ := hElems 0 (by simp)
        have hRest : readColumns bytes first (index + 1) count = .ok rest := by
          refine (ih (index + 1) rest).mpr ⟨by simpa using hLength, ?_⟩
          intro k hk
          obtain ⟨target', hTarget', hColumn'⟩ := hElems (k + 1) (by simp; omega)
          refine ⟨target', ?_, by simpa using hColumn'⟩
          have : first + 4 * (index + 1 + k) = first + 4 * (index + (k + 1)) := by omega
          rw [this]; exact hTarget'
        refine ⟨target, ?_, column, hColumn, rest, hRest, rfl⟩
        have : first + index * 4 = first + 4 * (index + 0) := by omega
        rw [this]; exact hTarget

theorem readTableMetadata_ok_iff {input : KBytes} (framing : LegacyFraming input)
    (table : Table) :
    readTableMetadata framing = .ok table ↔ MetadataAt framing table := by
  simp only [readTableMetadata, bind_ok, target_ok_iff, readFBTable_ok_iff, tableShape_ok_iff,
    exists_const]
  constructor
  · rintro ⟨rootStart, hRoot, root, ⟨rfl, wire⟩, hShape, version, hVersion, h⟩
    have hStop := wire.objectBounds.2
    split at h
    · obtain ⟨_, hThrow, -⟩ := bind_ok.mp h
      exact absurd hThrow throw_ne_ok
    rename_i hSupported
    simp only [ne_eq, Decidable.not_not] at hSupported
    obtain ⟨⟨first, count⟩, hVector, description, hDescription, numRows, hNumRows, columns,
      hColumns, metadata, hMetadata, hTable⟩ := by
      simpa only [bind_ok] using h
    simp only [pure_ok] at hTable
    subst hTable
    obtain ⟨hLength, hElems⟩ := (readColumns_ok_iff _ _ _ _ _).mp hColumns
    refine ⟨root, hRoot, wire, hShape, (signedScalar_ok_iff _ _ _ _ _ hStop).mp hVersion,
      hSupported, ⟨first, ?_, ?_⟩, (optionalString_ok_iff _ _ _ _).mp hDescription,
      (signedScalar_ok_iff _ _ _ _ _ hStop).mp hNumRows,
      (optionalString_ok_iff _ _ _ _).mp hMetadata⟩
    · simp only; rw [hLength]; exact (vector_ok_iff _ _ _ _ _ _).mp hVector
    · intro k hk
      simpa only [Nat.zero_add] using hElems k hk
  · rintro ⟨root, hRoot, wire, fields⟩
    have hStop := wire.objectBounds.2
    obtain ⟨first, hVector, hColumns⟩ := fields.columns
    refine ⟨root.start, hRoot, root, ⟨rfl, wire⟩, fields.shape, table.version,
      (signedScalar_ok_iff _ _ _ _ _ hStop).mpr fields.version, ?_⟩
    rw [ite_eq_right (by simp [fields.versionSupported])]
    simp only [bind_ok, pure_ok]
    refine ⟨(first, table.columns.length), (vector_ok_iff _ _ _ _ _ _).mpr hVector,
      table.description, (optionalString_ok_iff _ _ _ _).mpr fields.description,
      table.numRows, (signedScalar_ok_iff _ _ _ _ _ hStop).mpr fields.numRows,
      table.columns, ?_, table.metadata, (optionalString_ok_iff _ _ _ _).mpr fields.metadata, ?_⟩
    · refine (readColumns_ok_iff _ _ _ _ _).mpr ⟨rfl, ?_⟩
      intro k hk
      simpa only [Nat.zero_add] using hColumns k hk
    · rfl

end Silmaril.Proofs.Formats.Feather.V1.Metadata
