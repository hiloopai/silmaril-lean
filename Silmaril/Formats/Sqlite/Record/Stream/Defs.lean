module

public import Silmaril.Formats.Sqlite.Record.Raw.Defs
public import Silmaril.Formats.Sqlite.Record.Write.Defs

/-! SQLite file format §2.1. A frame is the complete cell payload after
overflow reconstruction. Its byte count comes from the cell, independently of
page capacity and of the record's own header-size field. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Record

/-- `Parsed` can be constructed by hand. Require its header and all its
column views to be exactly those obtained by reading its source. -/
def Parsed.WellFormed (record : Parsed) : Prop :=
  parse? record.source = some record

/-- Preserve the spelling of header varints and concatenate the column
bodies in serial order. No text conversion or integer narrowing occurs. -/
def Parsed.deparse (record : Parsed) : List UInt8 :=
  record.source.materialize.toList.take record.headerSize ++
    record.columns.toList.flatMap (fun column => column.payload.materialize.toList)

/-- Read one complete frame. Reject an oversized request before `take`
could silently shorten it. The returned views share only the framed bytes. -/
def parsePrefix? (length : Nat) (input : List UInt8) : Option (Parsed × List UInt8) :=
  if length ≤ input.length then
    (parse? (File.View.ofBytes (Bytes.ofList (input.take length)))).map
      (fun record => (record, input.drop length))
  else none

/-- These are the existing UTF-8 writer's admission limits. The estimate
counts serial varints and the size varint itself, as well as all bodies. -/
def Write.FitsLocalLimit (limit : Nat) (values : List Value) : Prop :=
  let codes := values.map Write.serialCode
  let serials := codes.flatMap fun code => (Varint.encode (UInt64.ofNat code)).toList
  values.length < limit ∧
    Write.headerSize serials.length + (codes.map fun code => (serialType code).width).sum ≤ limit

end Silmaril.Formats.Sqlite.Record
