module

public import Silmaril.Formats.Compression.Scsu.Initial.Thms

/-! Kernel-checked examples from UTS #6 (revision 4). -/

public section

namespace Silmaril.Formats.Compression.Scsu.Initial.Tests

open Silmaril.Formats.Compression.Scsu.Initial

/-- §9.1 German, "Öl fließt": nine bytes, all in the initial window. -/
def german : List UInt8 := [0xD6, 0x6C, 0x20, 0x66, 0x6C, 0x69, 0x65, 0xDF, 0x74]

theorem german_decodes : Decodes german "Öl fließt" := (wire_iff _ _).mpr (by decide)

theorem german_encode : encode "Öl fließt" = german := by decide

/-- §8.1 Table 8, preferred signature: `SQU FE FF` is U+FEFF. -/
theorem signature_decodes : Decodes [0x0E, 0xFE, 0xFF] "\uFEFF" := (wire_iff _ _).mpr (by decide)

/-- §7.3: a supplementary character as two quoted surrogates. -/
theorem supplementary_encode : encode "😀" = [0x0E, 0xD8, 0x3D, 0x0E, 0xDE, 0x00] := by decide

/-- §6.2: `SQ2` quotes from default dynamic window 2 (Cyrillic, `0400`). -/
theorem quote_cyrillic : Decodes [0x03, 0x9C] "М" := (wire_iff _ _).mpr (by decide)

/-- §6.2.1: `SQ1` with a byte below `80` quotes from static window 1 (`0080`). -/
theorem quote_static : Decodes [0x02, 0x41] "\u00C1" := (wire_iff _ _).mpr (by decide)

/-- §9.2 Russian starts with the locking shift `SC2`, which is outside this slice. -/
theorem russian_outside : decodeUnits [0x12, 0x9C, 0xBE, 0xC1, 0xBA, 0xB2, 0xB0] = none := by decide

/-- A lone high surrogate quoted by `SQU` decodes to code units that are no string's. -/
theorem lone_surrogate_units : decodeUnits [0x0E, 0xD8, 0x3D] = some [0xD83D] := by decide

end Silmaril.Formats.Compression.Scsu.Initial.Tests
