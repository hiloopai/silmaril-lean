module

import Silmaril.Formats.Sqlite.Record.Row.Write
meta import Silmaril.Formats.Sqlite.Record.Row.Write

/-! Run the record readers on SQLite table-leaf payloads and malformed frames.
Regenerate the independent comparisons with tests/formats/sqlite-record-images/check.py. -/

namespace Silmaril.Formats.Sqlite.Record

private meta def mixed : ByteArray :=
  ⟨#[13, 0, 8, 9, 2, 3, 5, 6, 7, 21, 16, 13, 12, 255, 127, 255, 127, 255,
     1, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 63, 244, 0, 0, 0, 0, 0, 0,
     97, 0, 195, 169, 0, 255]⟩
private meta def little : ByteArray := ⟨#[2, 21, 52, 216, 30, 221]⟩
private meta def big : ByteArray := ⟨#[2, 21, 216, 52, 221, 30]⟩
private meta def invalid : ByteArray := ⟨#[2, 15, 255]⟩

private meta def expected : List Value :=
  [.null, .integer 0, .integer 1, .integer (-129), .integer (-32769),
   .integer 1099511627776, .integer (-9223372036854775808), .real 0x3ff4000000000000,
   .text "a\x00é", .blob (.ofList [0, 255]), .text "", .blob .empty]

#guard Row.values? .utf8 mixed = some expected
#guard ((Row.write? mixed.size expected).map Snapshot.data) = some mixed
#guard (Row.write? (mixed.size - 1) expected).isNone
#guard ((Snapshot.read? Wire.record? mixed).map Blob.byteLength) = some 46
#guard ((Snapshot.read? Wire.record? mixed).bind fun (s : Wire.RecordSnapshot) => Wire.header? s.headerBytes) =
  some [0, 8, 9, 2, 3, 5, 6, 7, 21, 16, 13, 12]
#guard (List.range mixed.size).all fun i => (Wire.record? (mixed.extract 0 i)).isNone
#guard (Wire.record? (mixed.push 0)).isNone

private meta def framed := File.View.ofByteArray ⟨#[99, 2, 1, 42, 99]⟩
#guard ((framed.sub? 1 3).bind (Snapshot.readFrom? Wire.record?)).map Snapshot.data =
  some ⟨#[2, 1, 42]⟩
#guard ((framed.sub? 1 2).bind (Snapshot.readFrom? Wire.record?)).isNone

#guard Row.values? .utf16le little = some [.text "𝄞"]
#guard Row.values? .utf16be big = some [.text "𝄞"]
#guard Row.values? .utf16be little ≠ Row.values? .utf16le little
#guard (Row.values? .unspecified little).isNone
#guard (Row.values? .utf16le invalid).isNone
#guard (Row.sql? .utf8 invalid).isNone
#guard Row.result? .utf8 invalid = some [.text ⟨.utf8, ⟨#[255]⟩⟩]
#guard Row.raw? invalid = some #[.text (.ofList [255])]
#guard Row.result? .utf8 ⟨#[2, 14, 255]⟩ = some [.blob ⟨#[255]⟩]

-- Two-byte size and serial varints at SQLite's 127/128 boundary.
#guard Row.values? .utf8 (([129, 1] ++ List.replicate 127 (0 : UInt8)).toByteArray) =
  some (List.replicate 127 .null)
#guard Row.values? .utf8 (([3, 129, 0] ++ List.replicate 58 (0 : UInt8)).toByteArray) =
  some [.blob (.ofList (List.replicate 58 0))]

-- Overlong size and serial varints, with a nonminimal integer width.
private meta def wide : ByteArray := ⟨#[128, 4, 128, 2, 0, 0]⟩
#guard (Snapshot.read? Wire.record? wide).map Snapshot.data = some wide
#guard Row.values? .utf8 wide = Row.values? .utf8 ⟨#[2, 8]⟩
#guard Wire.serial? ⟨#[128, 2]⟩ = some (.integer 2)
#guard Wire.serial? ⟨#[2, 0]⟩ = none
#guard (Wire.serial? (List.replicate 9 255).toByteArray).isSome
#guard (Wire.header? ⟨#[2, 10]⟩).isNone
#guard (Wire.header? ⟨#[2, 11]⟩).isNone
#guard (Wire.header? ⟨#[2, 128]⟩).isNone
#guard (Wire.header? ⟨#[2, 1, 42]⟩).isNone
#guard (Wire.record? ⟨#[2, 10]⟩).isNone
#guard (Wire.record? ⟨#[0]⟩).isNone
#guard Row.sql? .utf8 ⟨#[1]⟩ = some []
#guard Wire.payload? 8 .empty = some (.integer 0)
#guard Wire.payload? 9 .empty = some (.integer 1)
#guard Wire.payload? 11 .empty = none
#guard Wire.payload? 1 ⟨#[0, 1]⟩ = none
#guard Wire.payload? 2 ⟨#[255]⟩ = none

-- Preserve noncanonical NaN until SQL observation. Negative zero remains distinct.
private meta def nan : ByteArray := ⟨#[2, 7, 255, 240, 0, 0, 0, 0, 0, 1]⟩
#guard Row.values? .utf8 nan = some [.real 0xfff0000000000001]
#guard Row.sql? .utf8 nan = some [none]
#guard Row.result? .utf8 nan = some [.null]
#guard Row.sql? .utf8 ⟨#[2, 7, 128, 0, 0, 0, 0, 0, 0, 0]⟩ =
  some [some (.real SQLite.Real.negZero)]

end Silmaril.Formats.Sqlite.Record
