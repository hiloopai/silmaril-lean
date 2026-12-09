module

public import Silmaril.Formats.Feather.V1.Physical.Defs
import Silmaril.Proofs.Formats.Feather.V1.Physical
import Silmaril.Formats.Feather.V1.Category.Thms

public section

namespace Silmaril.Formats.Feather.V1.Physical

open Silmaril Silmaril.Formats.Arrow

/-- A successful column walk yields the layout relation, with the cells'
kinds equal to the metadata kinds. -/
theorem checkColumns_sound {input : KBytes} {limit numRows index cursor : Nat}
    {columns : List Column} {kinds : List Category.Kind} {cells : List Cells}
    (checked : checkColumns input limit numRows index cursor columns kinds = .ok cells) :
    ColumnsWire input numRows cursor columns cells limit ∧ cells.map Cells.kind = kinds :=
  Proofs.Formats.Feather.V1.Physical.checkColumns_sound checked

/-- A successful check yields the mixed physical relation for its columns. -/
theorem readFile_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : List PhysicalColumn} (read : readFile framing = .ok observation) :
    ∃ table cells, Wire framing table cells observation :=
  Proofs.Formats.Feather.V1.Physical.readFile_sound read

/-- Every fixed-width witness is a mixed witness, with its columns tagged
`fixed` in the same order. -/
theorem of_fixed {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List (List (Option Fixed.Scalar))} {observation : List Fixed.PhysicalColumn}
    (wire : Fixed.Wire framing table cells observation) :
    Wire framing table (cells.map .fixed) (observation.map PhysicalColumn.ofFixed) :=
  Proofs.Formats.Feather.V1.Physical.of_fixed wire

/-- Every variable-width witness is a mixed witness, with its columns tagged
`variable` in the same order. -/
theorem of_binary {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List (List (Option ByteArray))} {observation : List Binary.PhysicalColumn}
    (wire : Binary.Wire framing table cells observation) :
    Wire framing table (cells.map .variable) (observation.map PhysicalColumn.ofBinary) :=
  Proofs.Formats.Feather.V1.Physical.of_binary wire

/-- Every witness of the CATEGORY profile is a mixed witness for the same
metadata and kinds, in the same order. Its PLAIN `int32` and `utf8` columns
become fixed-width and variable-width columns, and its CATEGORY columns keep
their indices and levels instead of the projected labels. -/
theorem of_category {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Category.Kind} {labels : List (List (Option Value))}
    {observation : Feather.V2.FlatTable}
    (wire : Category.Wire framing table kinds labels observation) :
    ∃ cells, cells.map Cells.kind = kinds ∧
      Wire framing table cells (physical table.columns cells) :=
  Proofs.Formats.Feather.V1.Physical.of_category wire

/-- For a fixed framing, the mixed physical relation is functional: the bytes
determine the table, the tagged cells and the physical columns. -/
theorem Wire.unique {input : KBytes} {framing : LegacyFraming input} {table table' : Table}
    {cells cells' : List Cells} {observation observation' : List PhysicalColumn}
    (wire : Wire framing table cells observation)
    (wire' : Wire framing table' cells' observation') :
    table = table' ∧ cells = cells' ∧ observation = observation' :=
  Proofs.Formats.Feather.V1.Physical.wire_unique wire wire'

/-- The input bytes alone determine the table, the tagged cells and the
physical columns: the two witnesses may use different framings of the same
input. -/
theorem Wire.unique_input {input : KBytes} {framing framing' : LegacyFraming input}
    {table table' : Table} {cells cells' : List Cells}
    {observation observation' : List PhysicalColumn}
    (wire : Wire framing table cells observation)
    (wire' : Wire framing' table' cells' observation') :
    table = table' ∧ cells = cells' ∧ observation = observation' := by
  obtain ⟨tables, kinds⟩ := Category.MetadataAt.unique_input wire.metadata wire'.metadata
  subst tables
  have same := Proofs.Formats.Feather.V1.Physical.columnsWire_unique wire.layout wire'.layout
    kinds
  subst same
  exact ⟨rfl, rfl, wire.observed.trans wire'.observed.symm⟩

end Silmaril.Formats.Feather.V1.Physical
