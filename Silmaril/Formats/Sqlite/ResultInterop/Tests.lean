module

import Silmaril.Formats.Sqlite.ResultInterop.Defs
import Silmaril.Formats.Relational.NamedTable.MixedIpc.FromParquet.Defs
import Silmaril.Data.IncludeBytes
import Batteries.Data.Except
meta import Silmaril.Formats.Sqlite.ResultInterop.Defs
meta import Silmaril.Formats.Relational.NamedTable.MixedIpc.FromParquet.Defs
meta import Silmaril.Data.IncludeBytes

namespace Silmaril.Formats.Sqlite.ResultInterop

open Silmaril.Relational Silmaril.SQLite.Relational
open Silmaril.Formats.Arrow
open Silmaril.Formats.Relational
open Silmaril.Formats.Relational.NamedTable.MixedIpc

private def integerFirst : Descriptor := ⟨false, ("i", true), ("b", true)⟩
private def blobFirst : Descriptor := ⟨true, ("i", true), ("b", true)⟩
private def required : Descriptor := ⟨false, ("i", false), ("b", false)⟩

private def rows : List (List SqlValue) :=
  [[.integer 2147483647, .blob ⟨#[0, 255]⟩],
   [.integer (-2147483648), .blob ByteArray.empty],
   [.integer 2147483647, .blob ⟨#[0, 255]⟩],
   [.null, .null]]

#guard fromArrow integerFirst (toArrow integerFirst rows) = .ok rows
#guard fromArrow blobFirst (toArrow blobFirst (rows.map List.reverse)) = .ok (rows.map List.reverse)
#guard fromArrow integerFirst (toArrow integerFirst []) = .ok []

#guard (match toTable integerFirst (rows ++ [[.null]]) with
  | .error (.row 4 (.width 1)) => true
  | _ => false)
#guard encodeRow integerFirst [.null] = .error (.width 1)
#guard encodeRow integerFirst [.integer 2147483648, .null] = .error (.integerOutOfRange 2147483648)
#guard encodeRow integerFirst [.integer (-2147483649), .null] = .error (.integerOutOfRange (-2147483649))
#guard encodeRow integerFirst [.text (.utf8 "12"), .null] = .error (.storageClass .integer .text)
#guard encodeRow integerFirst [SqlValue.ofRealBits 0, .null] = .error (.storageClass .integer .real)
#guard encodeRow integerFirst [.null, .text (.utf8 "")] = .error (.storageClass .blob .text)
#guard encodeRow required [.null, .blob ByteArray.empty] = .error (.requiredNull .int32)
#guard encodeRow required [.integer 0, .null] = .error (.requiredNull .binaryView)

private def invalid : Scan.Table required.schema Cell := [required.row (some 0, none)]
#guard fromTable required invalid = .error (.row 0 (.requiredNull .binaryView))
#guard fromArrow integerFirst (toArrow blobFirst []) = .error .schemaMismatch
#guard fromArrow integerFirst (toArrow required []) = .error .schemaMismatch
#guard fromArrow { integerFirst with integer := ("other", true) } (toArrow integerFirst []) =
  .error .schemaMismatch

private def oneBatch (outcome : Events.Termination String) : Events.EventStream Label Cell String :=
  .ok ⟨integerFirst.schema,
    ⟨[AlignedColumns.ofRows [integerFirst.row (some 5, none)]], outcome⟩⟩

#guard fromArrow integerFirst (oneBatch .closed) = .error (.termination .closed)
#guard fromArrow integerFirst (oneBatch (.readError "read")) = .error (.termination (.readError "read"))
#guard fromArrow integerFirst (oneBatch (.closeError "close")) = .error (.termination (.closeError "close"))
#guard fromArrow integerFirst (.error "open") = .error (.openError "open")

/-- Exercise the existing named import and native Arrow IPC codec with different batch
boundaries, then decode the native observation back to SQLite storage values. -/
private def ipcRoundTrip : Bool := Id.run do
  let empty : Database String := fun _ => none
  let .ok db := NamedTable.importArrow empty "result" integerFirst.schema (toArrow integerFirst rows)
    | return false
  let .ok bytes := Export.emit db "result" integerFirst [1, 0, 3] {} | return false
  let .ok prepared := read {} bytes | return false
  if prepared.descriptor ≠ integerFirst || prepared.batches.map List.length ≠ [1, 0, 3] then
    return false
  let trace : Events.EventStream Label Cell String := .ok ⟨prepared.descriptor.schema,
    ⟨prepared.batches.map (fun batch => AlignedColumns.ofRows (batch.map prepared.descriptor.row)),
      .eos⟩⟩
  return decide (fromArrow integerFirst trace = .ok rows)

#guard ipcRoundTrip

/-- Reuse the checked projected Parquet fixture with the empty middle row group. -/
private def parquetRead : Bool := Id.run do
  let empty : Database String := fun _ => none
  let ordinal : Silmaril.Formats.Parquet.Int32ByteArrayGroup.Field := ⟨"ordinal", .required⟩
  let payload : Silmaril.Formats.Parquet.Int32ByteArrayGroup.Field := ⟨"payload", .optional⟩
  let bytes := include_bytes "../../../../data/parquet-int32-byte-array-file/empty-middle-v2.parquet"
  let .ok db := FromParquet.importNamed empty "result" {} {} ⟨bytes⟩ ordinal payload | return false
  let expected := FromParquet.descriptor ordinal payload
  let actual := fromArrow expected (NamedTable.exportArrow db "result" [3, 0, 2])
  return decide (actual = .ok
    [[.integer (-2147483648), .null],
     [.integer 0, .blob ByteArray.empty],
     [.integer 17, .blob ⟨#[255, 0]⟩],
     [.integer 2147483647, .blob ⟨#[128]⟩],
     [.integer (-1), .blob ⟨#[120, 121]⟩]])

#guard parquetRead

end Silmaril.Formats.Sqlite.ResultInterop
