module

public import Silmaril.Formats.Feather.V1.Category.Defs
import Silmaril.Proofs.Formats.Feather.V1.FlatBuffers

public section

/-! Every witness of the V1 nullable PLAIN profile is a witness of the V1
CATEGORY profile, for the same metadata, with every column of kind `plain`. -/

namespace Silmaril.Proofs.Formats.Feather.V1.CategoryOfPlain

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.FlatBuffers

theorem columns_metadata {bytes : KBytes} {first : Nat}
    {columns : List Silmaril.Formats.Feather.V1.Column}
    (plain : Metadata.ColumnsAt bytes first columns) :
    Category.ColumnsAt bytes first columns (columns.map fun _ => .plain) := by
  refine ⟨by simp, ?_⟩
  intro k h h'
  obtain ⟨target, offset, table, start, wire, fields⟩ := plain k h
  refine ⟨target, offset, table, start, wire, ?_⟩
  simp only [List.getElem_map]
  have elided : SlotAt bytes table 2 1 none :=
    .absent (Proofs.Formats.Feather.V1.FlatBuffers.slotAt_none_iff.mp fields.metadataTypeAbsent)
  exact ⟨fields.shape, ⟨.default elided, fields.metadataAbsent⟩, fields.values,
    fields.name, fields.userMetadata⟩

theorem metadata {input : KBytes} {framing : LegacyFraming input} {table : Table}
    (plain : Metadata.MetadataAt framing table) :
    Category.MetadataAt framing table (table.columns.map fun _ => .plain) := by
  obtain ⟨root, offset, wire, fields⟩ := plain
  obtain ⟨first, vector, columns⟩ := fields.columns
  exact ⟨root, offset, wire, fields.shape, fields.version, fields.versionSupported,
    ⟨first, vector, columns_metadata columns⟩, fields.description, fields.numRows,
    fields.metadata⟩

theorem layout {input : KBytes} {numRows : Nat} :
    ∀ {cursor stop : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {cells : List (List (Option Value))},
      Plain.ColumnsWire input numRows cursor columns cells stop →
      Category.ColumnsWire input numRows cursor columns (columns.map fun _ => .plain) cells stop
  | _, _, _, _, .nil cursor => .nil cursor
  | _, _, _, _, .cons first rest => .cons first (layout rest)

theorem fields_eq (columns : List Silmaril.Formats.Feather.V1.Column) :
    (columns.zip (columns.map fun _ => Category.Kind.plain)).map
        (fun pair => Category.fieldOf pair.1 pair.2) = columns.map Plain.fieldOf := by
  induction columns with
  | nil => rfl
  | cons column columns ih =>
    simp only [List.map_cons, List.zip_cons_cons, Category.fieldOf]
    rw [← ih]
    rfl

theorem wire_of_plain {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List (List (Option Value))} {observation : Silmaril.Formats.Feather.V2.FlatTable}
    (wire : Plain.Wire framing table cells observation) :
    Category.Wire framing table (table.columns.map fun _ => .plain) cells observation :=
  ⟨metadata wire.metadata, wire.headerPadding, layout wire.layout,
    by rw [wire.fields, fields_eq], wire.rows⟩

end Silmaril.Proofs.Formats.Feather.V1.CategoryOfPlain
