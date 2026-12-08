module

public import Silmaril.Formats.Feather.V1.Physical.Defs
import Silmaril.Proofs.Formats.Feather.V1.Physical

public section

namespace Silmaril.Formats.Feather.V1.Physical

open Silmaril Silmaril.Formats.Arrow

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

end Silmaril.Formats.Feather.V1.Physical
