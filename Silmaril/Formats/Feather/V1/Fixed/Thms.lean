module

public import Silmaril.Formats.Feather.V1.Fixed.Defs
import Silmaril.Proofs.Formats.Feather.V1.Fixed

public section

namespace Silmaril.Formats.Feather.V1.Fixed

open Silmaril Silmaril.Formats.Arrow

/-- A successful column check yields the column relation at the cursor. -/
theorem checkColumn_sound {input : KBytes} {numRows index cursor : Nat} {column : Column}
    {cells : List (Option Scalar)}
    (checked : checkColumn input numRows index cursor column = .ok cells) :
    ColumnWire input numRows cursor column cells :=
  Proofs.Formats.Feather.V1.Fixed.checkColumn_sound checked

/-- A successful check yields the physical relation for its columns. -/
theorem readFile_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : List PhysicalColumn} (read : readFile framing = .ok observation) :
    ∃ table cells, Wire framing table cells observation :=
  Proofs.Formats.Feather.V1.Fixed.readFile_sound read

/-- For `int32` columns the adapter agrees with the nullable PLAIN profile's
cells. -/
theorem int32_adapter {input : KBytes} {array : PrimitiveArray} {start index : Nat}
    (type : array.type = .int32) :
    (cellAt input array start index).bind Scalar.toArrowValue =
      Plain.cellAt input array start index :=
  Proofs.Formats.Feather.V1.Fixed.int32_adapter type

end Silmaril.Formats.Feather.V1.Fixed
