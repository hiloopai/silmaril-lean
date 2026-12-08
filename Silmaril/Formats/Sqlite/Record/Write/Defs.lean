module

public import Silmaril.Formats.Sqlite.File.Write.Defs
public import Silmaril.Formats.Sqlite.Record.Defs
public import Silmaril.Formats.Sqlite.IntTable.Defs

/-! UTF-8 format-4 records for packed table leaves, including the fixed sample. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Record.Write

/-- Use the shortest signed representation, including the format-4 constants. -/
def integerCode (value : Int64) : Nat :=
  if value == 0 then 8 else if value == 1 then 9 else
    ([1, 2, 3, 4, 5].find? fun code =>
      let bound : Int := 2 ^ (8 * (serialType code).width - 1)
      decide (-bound ≤ value.toInt ∧ value.toInt < bound)).getD 6

def serialCode : Value → Nat
  | .null => 0
  | .integer value => integerCode value
  | .real _ => 7
  | .text value => 13 + 2 * value.utf8ByteSize
  | .blob value => 12 + 2 * value.length

/-- Encode a record entirely local to one 512-byte table leaf. The size
guard precedes copying text/blob payloads. The header length includes its
own varint, which takes at most two bytes at this page size. -/
def local? (values : List Value) : Option (List UInt8) := do
  let limit := File.Write.pageSize - 35
  guard (values.length < limit)
  let codes := values.map serialCode
  let widths := codes.map fun code => (serialType code).width
  guard (widths.sum ≤ limit)
  let serials := codes.flatMap fun code => (Varint.encode (UInt64.ofNat code)).toList
  let size := serials.length + (if serials.length < 127 then 1 else 2)
  guard (size + widths.sum ≤ limit)
  let body := (values.zip widths).flatMap fun (value, width) =>
    match value with
    | .null => []
    | .integer i => File.Write.be width i.toUInt64.toNat
    | .real bits => File.Write.be width bits.toNat
    | .text s => s.toUTF8.data.toList
    | .blob b => b.toList
  return (Varint.encode (UInt64.ofNat size)).toList ++ serials ++ body

/-- The INTEGER PRIMARY KEY alias is serialized as NULL. The amount always
uses serial type 6, an eight-byte signed big-endian integer. -/
def amount (value : Int64) : List UInt8 :=
  [3, 0, 6] ++ File.Write.be 8 value.toUInt64.toNat

@[simp] theorem amount_length (value : Int64) : (amount value).length = 11 := by
  simp [amount]

/-- The sole sqlite_schema record, with root page 2. The record-header length
includes its own one-byte varint. Each serial type uses SQLite's varint codec. -/
def schema : List UInt8 :=
  let kind := "table".toUTF8.data.toList
  let name := "sample".toUTF8.data.toList
  let sql := IntTable.schemaSql.toUTF8.data.toList
  let textCode := fun (length : Nat) => 13 + 2 * length
  let codes := [textCode kind.length, textCode name.length, textCode name.length, 1,
    textCode sql.length]
  let serials := codes.flatMap (fun code => (Varint.encode (UInt64.ofNat code)).toList)
  [UInt8.ofNat (serials.length + 1)] ++ serials ++ kind ++ name ++ name ++ [2] ++ sql

end Silmaril.Formats.Sqlite.Record.Write
