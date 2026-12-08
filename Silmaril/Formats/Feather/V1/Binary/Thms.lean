module

public import Silmaril.Formats.Feather.V1.Binary.Defs
import Silmaril.Proofs.Formats.Feather.V1.Binary

public section

namespace Silmaril.Formats.Feather.V1.Binary

open Silmaril Silmaril.Formats.Arrow

/-- A successful column check yields the column relation at the cursor. -/
theorem checkColumn_sound {input : KBytes} {numRows index cursor : Nat} {column : Column}
    {cells : List (Option ByteArray)}
    (checked : checkColumn input numRows index cursor column = .ok cells) :
    ColumnWire input numRows cursor column cells :=
  Proofs.Formats.Feather.V1.Binary.checkColumn_sound checked

/-- A successful check yields the physical relation for its columns. -/
theorem readFile_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : List PhysicalColumn} (read : readFile framing = .ok observation) :
    ∃ table cells, Wire framing table cells observation :=
  Proofs.Formats.Feather.V1.Binary.readFile_sound read

/-- A witness binds the metadata the checker reads, and its first column
satisfies the column relation. -/
theorem first_column {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List (List (Option ByteArray))} {observation : List PhysicalColumn}
    {column : Column} {columns : List Column}
    (wire : Wire framing table cells observation) (first : table.columns = column :: columns) :
    readTableMetadata framing = .ok table ∧
      ∃ columnCells, ColumnWire input table.numRows Int32.dataStart column columnCells :=
  Proofs.Formats.Feather.V1.Binary.first_column wire first

/-- The adapter boundary: a `utf8` cell of the nullable PLAIN profile is the
byte cell at the same offsets, decoded with `String.fromUTF8?`. -/
theorem utf8_adapter {input : KBytes} {array : PrimitiveArray} {start index : Nat}
    (type : array.type = .utf8) :
    Plain.cellAt input array start index =
      (cellAt input array start index).bind fun bytes => (String.fromUTF8? bytes).map .utf8 :=
  Proofs.Formats.Feather.V1.Binary.utf8_adapter type

/-- The `utf8` obligations of the nullable PLAIN profile include the offset
and text obligations of this layer. -/
theorem of_utf8 {input : KBytes} {array : PrimitiveArray} {start : Nat}
    (type : array.type = .utf8) (wire : Plain.Utf8Wire input array start) :
    OffsetsWire input array start ∧ TextWire input array start :=
  Proofs.Formats.Feather.V1.Binary.of_utf8 type wire

end Silmaril.Formats.Feather.V1.Binary
