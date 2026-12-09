module

public import Silmaril.Formats.Feather.V1.Category.Defs
import Silmaril.Formats.Feather.V1.FlatBuffers.Thms
import Silmaril.Formats.Feather.V1.Metadata.Thms
import Silmaril.Proofs.Formats.Feather.V1.FlatBuffers
import Silmaril.Proofs.Formats.Feather.V1.Metadata
import Silmaril.Proofs.Formats.Feather.V1.Category
import Init.Omega

public section

/-! Completeness of the CATEGORY-profile metadata reader: every witness of
`Category.MetadataAt` is the reader's output. With `readMetadata_sound` this
makes the relation functional in the framed metadata bytes. -/

namespace Silmaril.Proofs.Formats.Feather.V1.CategoryComplete

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.FlatBuffers Silmaril.Formats.Feather.V1.Category
open Silmaril.Proofs.Formats.Feather.V1.FlatBuffers (bind_ok pure_ok)

theorem checkCode_true {condition : Bool} {error : Silmaril.Formats.Feather.V1.Error}
    (h : condition = true) : checkCode condition error = .ok () := by
  simp [checkCode, h]

theorem requireSome_some {α : Type} {a : α} : requireSome (some a) = .ok a := rfl

theorem readCategory_complete {bytes : KBytes} {table : FBTable} {metadata : Levels}
    (wire : TableAt bytes table) (fields : CategoryTable bytes table metadata) :
    readCategory bytes table.start = .ok metadata := by
  have hStop := wire.objectBounds.2
  obtain ⟨position, hRef, hLevels⟩ := fields.levels
  obtain ⟨code, hCode, hLe, hOrdered⟩ := fields.ordered
  simp only [readCategory, bind_ok]
  refine ⟨table, (readFBTable_ok_iff _ _ _).mpr ⟨rfl, wire⟩, (),
    Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mpr fields.shape, some position,
    (reference_ok_iff _ _ _ _).mpr hRef, position, rfl, metadata.levels,
    (Metadata.readPrimitiveArray_ok_iff _ _ _).mpr hLevels, code,
    (scalar_ok_iff _ _ _ _ _ hStop).mpr hCode, (), checkCode_true (by simpa using hLe), ?_⟩
  rw [← hOrdered]
  rfl

theorem readTimeUnit_complete {bytes : KBytes} {table : FBTable} {unit : Nat}
    (wire : TableAt bytes table) (field : ScalarField bytes table 0 1 unit) (bound : unit ≤ 3) :
    readTimeUnit bytes table = .ok unit := by
  simp only [readTimeUnit, bind_ok]
  exact ⟨unit, (scalar_ok_iff _ _ _ _ _ wire.objectBounds.2).mpr field, (),
    checkCode_true (by simpa using bound), rfl⟩

theorem readTemporalTable_complete {bytes : KBytes} {table : FBTable} {metadata : Temporal}
    (wire : TableAt bytes table) (fields : TemporalTable bytes table metadata) :
    readTemporalTable bytes table metadata.tag = .ok metadata := by
  cases metadata with
  | timestamp unit timezone =>
    obtain ⟨shape, field, bound, zone⟩ := fields
    simp only [Temporal.tag, readTemporalTable, bind_ok]
    exact ⟨(), Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mpr shape, unit,
      readTimeUnit_complete wire field bound, timezone,
      (optionalString_ok_iff _ _ _ _).mpr zone, rfl⟩
  | date =>
    simp only [Temporal.tag, readTemporalTable, bind_ok]
    exact ⟨(), Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mpr fields, rfl⟩
  | time unit =>
    obtain ⟨shape, field, bound⟩ := fields
    simp only [Temporal.tag, readTemporalTable, bind_ok]
    exact ⟨(), Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mpr shape, unit,
      readTimeUnit_complete wire field bound, rfl⟩

theorem Temporal.tag_range (metadata : Temporal) : 2 ≤ metadata.tag ∧ metadata.tag ≤ 4 := by
  cases metadata <;> simp [Temporal.tag]

/-- The tagged branch of the union reader, once the tag slot is stored. -/
theorem readTaggedUnion_complete {bytes : KBytes} {table : FBTable} {kind : Kind}
    (wire : TableAt bytes table) (union : UnionWire bytes table kind) {tag : Nat}
    (field : ScalarField bytes table 2 1 tag)
    (tagOf : match kind with
      | .plain => tag = 0
      | .category _ => tag = 1
      | .temporal metadata => tag = metadata.tag) :
    readTaggedUnion bytes table = .ok kind := by
  have hStop := wire.objectBounds.2
  have readTag : scalar bytes table 2 1 = .ok tag := (scalar_ok_iff _ _ _ _ _ hStop).mpr field
  simp only [readTaggedUnion, bind_ok]
  refine ⟨tag, readTag, ?_⟩
  cases kind with
  | plain =>
    simp only at tagOf
    subst tagOf
    simp only [ite_true]
    rw [(absent_ok_iff _ _ _).mpr union.2]
    rfl
  | category metadata =>
    simp only at tagOf
    subst tagOf
    obtain ⟨_, position, hRef, category, start, categoryWire, fields⟩ := union
    simp only [show (1 : Nat) ≠ 0 by decide, ite_false, ite_true, readCategoryUnion, bind_ok]
    subst start
    exact ⟨1, readTag, (), rfl, some category.start, (reference_ok_iff _ _ _ _).mpr hRef,
      category.start, rfl, metadata, readCategory_complete categoryWire fields, rfl⟩
  | temporal metadata =>
    simp only at tagOf
    subst tagOf
    obtain ⟨lo, hi⟩ := Temporal.tag_range metadata
    obtain ⟨_, position, hRef, member, start, memberWire, fields⟩ := union
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [readTemporalUnion, bind_ok]
    subst start
    exact ⟨(), checkCode_true (by simp; omega), some member.start,
      (reference_ok_iff _ _ _ _).mpr hRef, member.start, rfl, member,
      (readFBTable_ok_iff _ _ _).mpr ⟨rfl, memberWire⟩, metadata,
      readTemporalTable_complete memberWire fields, rfl⟩

theorem union_tag {bytes : KBytes} {table : FBTable} {kind : Kind}
    (union : UnionWire bytes table kind) :
    ∃ tag, ScalarField bytes table 2 1 tag ∧ (match kind with
      | .plain => tag = 0
      | .category _ => tag = 1
      | .temporal metadata => tag = metadata.tag) := by
  cases kind with
  | plain => exact ⟨0, union.1, rfl⟩
  | category _ => exact ⟨1, union.1, rfl⟩
  | temporal metadata => exact ⟨metadata.tag, union.1, rfl⟩

theorem readUnion_complete {bytes : KBytes} {table : FBTable} {kind : Kind}
    (wire : TableAt bytes table) (union : UnionWire bytes table kind) :
    readUnion bytes table = .ok kind := by
  obtain ⟨tag, field, tagOf⟩ := union_tag union
  unfold readUnion
  cases field with
  | default slot =>
    rw [(slot_ok_iff _ _ _ _ _).mpr slot]
    cases kind with
    | plain =>
      simp only
      rw [(absent_ok_iff _ _ _).mpr union.2]
      rfl
    | category _ => simp at tagOf
    | temporal metadata =>
      have := (Temporal.tag_range metadata).1
      simp only at tagOf
      omega
  | stored slot =>
    rw [(slot_ok_iff _ _ _ _ _).mpr slot]
    exact readTaggedUnion_complete wire union (.stored slot) tagOf

theorem readColumnKind_complete {bytes : KBytes} {position : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {kind : Kind}
    (at_ : ColumnAt bytes position column kind) :
    readColumnKind bytes position = .ok (column, kind) := by
  obtain ⟨table, rfl, wire, fields⟩ := at_
  obtain ⟨values, hRef, hValues⟩ := fields.values
  simp only [readColumnKind, bind_ok]
  exact ⟨table, (readFBTable_ok_iff _ _ _).mpr ⟨rfl, wire⟩, (),
    Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mpr fields.shape, kind,
    readUnion_complete wire fields.union, some values, (reference_ok_iff _ _ _ _).mpr hRef,
    values, rfl, column.name, (optionalString_ok_iff _ _ _ _).mpr fields.name, column.values,
    (Metadata.readPrimitiveArray_ok_iff _ _ _).mpr hValues, column.userMetadata,
    (optionalString_ok_iff _ _ _ _).mpr fields.userMetadata, rfl⟩

theorem readColumnKinds_complete (bytes : KBytes) (first : Nat) :
    ∀ (pairs : List (Silmaril.Formats.Feather.V1.Column × Kind)) (index : Nat),
      (∀ k (h : k < pairs.length), ∃ target,
        UOffset bytes (first + 4 * (index + k)) target ∧
          ColumnAt bytes target pairs[k].1 pairs[k].2) →
      readColumnKinds bytes first index pairs.length = .ok pairs
  | [], _, _ => rfl
  | (column, kind) :: pairs, index, elems => by
    obtain ⟨target, hTarget, hColumn⟩ := elems 0 (by simp)
    have rest := readColumnKinds_complete bytes first pairs (index + 1) (by
      intro k hk
      obtain ⟨target', hTarget', hColumn'⟩ := elems (k + 1) (by simp; omega)
      refine ⟨target', ?_, by simpa using hColumn'⟩
      have : first + 4 * (index + 1 + k) = first + 4 * (index + (k + 1)) := by omega
      rw [this]; exact hTarget')
    simp only [List.length_cons, readColumnKinds, bind_ok]
    refine ⟨target, (target_ok_iff _ _ _).mpr ?_, (column, kind),
      readColumnKind_complete hColumn, pairs, rest, rfl⟩
    have : first + index * 4 = first + 4 * (index + 0) := by omega
    rw [this]; exact hTarget

theorem readMetadata_complete {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Kind} (rel : Category.MetadataAt framing table kinds) :
    readMetadata framing = .ok (table, kinds) := by
  obtain ⟨root, hRoot, wire, fields⟩ := rel
  have hStop := wire.objectBounds.2
  obtain ⟨first, hVector, hLength, hColumns⟩ := fields.columns
  have zipLength : (table.columns.zip kinds).length = table.columns.length := by
    simp [hLength]
  have hPairs := readColumnKinds_complete framing.metadataBytes first (table.columns.zip kinds) 0
    (by
      intro k hk
      have hk' : k < table.columns.length := by omega
      have hk'' : k < kinds.length := by omega
      obtain ⟨target, hTarget, hColumn⟩ := hColumns k hk' hk''
      exact ⟨target, by simpa using hTarget, by simpa using hColumn⟩)
  rw [zipLength] at hPairs
  simp only [readMetadata, bind_ok]
  refine ⟨root.start, (target_ok_iff _ _ _).mpr hRoot, root,
    (readFBTable_ok_iff _ _ _).mpr ⟨rfl, wire⟩, (),
    Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mpr fields.shape, table.version,
    (signedScalar_ok_iff _ _ _ _ _ hStop).mpr fields.version, (),
    checkCode_true (by simp [fields.versionSupported]), (first, table.columns.length),
    (vector_ok_iff _ _ _ _ _ _).mpr hVector, table.description,
    (optionalString_ok_iff _ _ _ _).mpr fields.description, table.numRows,
    (signedScalar_ok_iff _ _ _ _ _ hStop).mpr fields.numRows, table.columns.zip kinds, hPairs,
    table.metadata, (optionalString_ok_iff _ _ _ _).mpr fields.metadata, ?_⟩
  simp only [pure_ok, Prod.mk.injEq]
  have fsts : (table.columns.zip kinds).map Prod.fst = table.columns :=
    List.map_fst_zip (by omega)
  have snds : (table.columns.zip kinds).map Prod.snd = kinds :=
    List.map_snd_zip (by omega)
  rw [fsts, snds]
  exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Formats.Feather.V1.CategoryComplete
