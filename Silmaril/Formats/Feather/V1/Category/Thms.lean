module

public import Silmaril.Formats.Feather.V1.Category.Defs
public import Silmaril.Prelude.Bytes.Equiv.Thms
import Silmaril.Proofs.Formats.Feather.V1.Category
import Silmaril.Proofs.Formats.Feather.V1.CategoryOfPlain
import Silmaril.Proofs.Formats.Feather.V1.CategoryComplete
import Silmaril.Proofs.Formats.Feather.V1.CategoryCongr

public section

namespace Silmaril.Formats.Feather.V1.Category

open Silmaril

/-- The metadata reader is sound for the declarative CATEGORY metadata
relation, including the per-column union tag, levels and `ordered`. -/
theorem readMetadata_sound {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Kind} (read : readMetadata framing = .ok (table, kinds)) :
    MetadataAt framing table kinds :=
  Proofs.Formats.Feather.V1.Category.readMetadata_sound read

/-- A successful check yields the whole-file relation for its kinds and table. -/
theorem readFile_sound {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Kind} {observation : V2.FlatTable}
    (read : readFile framing = .ok (table, kinds, observation)) :
    ∃ columns, Wire framing table kinds columns observation :=
  Proofs.Formats.Feather.V1.Category.readFile_sound read

/-- A `plain` column has no union value. -/
theorem plain_no_value {bytes : KBytes} {table : FBTable}
    (wire : UnionWire bytes table .plain) {position : Nat} :
    ¬ FlatBuffers.RefField bytes table 3 (some position) :=
  Proofs.Formats.Feather.V1.Category.plain_no_value wire

/-- A `NONE` tag (elided or stored 0) with a present union value has no kind. -/
theorem none_tag_with_value {bytes : KBytes} {table : FBTable}
    (tag : FlatBuffers.ScalarField bytes table 2 1 0) {position : Nat}
    (value : FlatBuffers.RefField bytes table 3 (some position)) (kind : Kind) :
    ¬ UnionWire bytes table kind :=
  Proofs.Formats.Feather.V1.Category.none_tag_with_value tag value kind

/-- A `CategoryMetadata` tag without a union value has no kind. -/
theorem category_tag_without_value {bytes : KBytes} {table : FBTable}
    (tag : FlatBuffers.ScalarField bytes table 2 1 1)
    (missing : FlatBuffers.RefField bytes table 3 none) (kind : Kind) :
    ¬ UnionWire bytes table kind :=
  Proofs.Formats.Feather.V1.Category.category_tag_without_value tag missing kind

/-- The CATEGORY column checker is sound for `CategoryColumnWire`. -/
theorem checkCategoryColumn_sound {input : KBytes} {numRows index cursor : Nat}
    {column : Column} {metadata : Levels} {cells : List (Option Arrow.Value)}
    (checked : checkCategoryColumn input numRows index cursor column metadata = .ok cells) :
    CategoryColumnWire input numRows cursor column metadata cells :=
  Proofs.Formats.Feather.V1.Category.checkCategoryColumn_sound checked

/-- Metadata with only elided union tags is CATEGORY-profile metadata with every
column of kind `plain`. -/
theorem metadata_of_plain {input : KBytes} {framing : LegacyFraming input} {table : Table}
    (plain : Metadata.MetadataAt framing table) :
    MetadataAt framing table (table.columns.map fun _ => .plain) :=
  Proofs.Formats.Feather.V1.CategoryOfPlain.metadata plain

/-- The metadata reader is complete: every witness of the declarative metadata
relation is its output. -/
theorem readMetadata_complete {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Kind} (rel : MetadataAt framing table kinds) :
    readMetadata framing = .ok (table, kinds) :=
  Proofs.Formats.Feather.V1.CategoryComplete.readMetadata_complete rel

theorem readMetadata_ok_iff {input : KBytes} (framing : LegacyFraming input) (table : Table)
    (kinds : List Kind) :
    readMetadata framing = .ok (table, kinds) ↔ MetadataAt framing table kinds :=
  ⟨readMetadata_sound, readMetadata_complete⟩

/-- The category metadata reader is invariant under content-equivalent
metadata bytes, even when the full-file KBytes trees differ. -/
theorem readMetadata_content {input input' : KBytes}
    (framing : LegacyFraming input) (framing' : LegacyFraming input')
    (same : framing.metadataBytes ≈ framing'.metadataBytes) :
    readMetadata framing = readMetadata framing' :=
  Proofs.Formats.Feather.V1.CategoryCongr.readMetadata_content framing framing' same

/-- Metadata witnesses determine the same table and category kinds across
well-formed KBytes trees with content-equivalent metadata bytes. -/
theorem MetadataAt.unique_content {input input' : KBytes}
    {framing : LegacyFraming input} {framing' : LegacyFraming input'}
    {table table' : Table} {kinds kinds' : List Kind}
    (rel : MetadataAt framing table kinds) (rel' : MetadataAt framing' table' kinds')
    (same : framing.metadataBytes ≈ framing'.metadataBytes) :
    table = table' ∧ kinds = kinds' := by
  have h := (readMetadata_complete rel).symm.trans
    ((readMetadata_content framing framing' same).trans (readMetadata_complete rel'))
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact h

/-- For a fixed framing, the metadata bytes determine the table and the
per-column kinds. -/
theorem MetadataAt.unique {input : KBytes} {framing : LegacyFraming input}
    {table table' : Table} {kinds kinds' : List Kind}
    (rel : MetadataAt framing table kinds) (rel' : MetadataAt framing table' kinds') :
    table = table' ∧ kinds = kinds' := by
  have h := (readMetadata_complete rel).symm.trans (readMetadata_complete rel')
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact h

/-- The metadata reader depends on the framing only through the input bytes:
two framings of the same input give the same result. -/
theorem readMetadata_framing {input : KBytes} (framing framing' : LegacyFraming input) :
    readMetadata framing = readMetadata framing' :=
  Proofs.Formats.Feather.V1.CategoryCongr.readMetadata_framing framing framing'

/-- The input bytes determine the table and the per-column kinds, for any two
framings of that input. -/
theorem MetadataAt.unique_input {input : KBytes} {framing framing' : LegacyFraming input}
    {table table' : Table} {kinds kinds' : List Kind}
    (rel : MetadataAt framing table kinds) (rel' : MetadataAt framing' table' kinds') :
    table = table' ∧ kinds = kinds' := by
  have h := (readMetadata_complete rel).symm.trans
    ((readMetadata_framing framing framing').trans (readMetadata_complete rel'))
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact h

end Silmaril.Formats.Feather.V1.Category
