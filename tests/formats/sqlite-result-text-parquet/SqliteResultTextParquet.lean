module

import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Defs
import Batteries.Data.Except

open Silmaril.Formats (Bytes)
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.MixedV1Writer.FromIpc
open Silmaril.Formats.Sqlite.ResultInterop.Utf8
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet
open Silmaril.SQLite.Relational (SqlValue)

private def limits : FlatProjection.Events.Limits := {}
private def descriptor (textFirst : Bool) : Descriptor := ⟨textFirst, ("id", true), ("名'前", true)⟩

private def fixture : List (List SqlValue) :=
  let nulText := "雪" ++ String.singleton (Char.ofNat 0) ++ "🙂"
  let multibyte := "雪🙂e" ++ String.singleton (Char.ofNat 0x301)
  [[.integer (-2147483648), .null], [.integer 0, .text (.utf8 "")],
   [.integer 2147483647, .text (.utf8 nulText)], [.null, .text (.utf8 "café,'\n雪")],
   [.integer 7, .text (.utf8 multibyte)], [.null, .null], [.integer 7, .text (.utf8 multibyte)]]

private def check (name : String) (holds : Prop) [Decidable holds] : IO Unit :=
  unless holds do throw (IO.userError s!"SQLite TEXT Parquet: {name}")

private def checkedRead (desc : Descriptor) (wire : Bytes) (rows : List (List SqlValue)) :
    IO (Readback desc) := do
  let result ← match decode limits desc wire with
    | .ok value => pure value
    | .error cause => throw (IO.userError s!"Parquet read rejected: {repr cause}")
  check "exact SQLite rows" (result.rows = rows)
  check "exact typed observation" (fromTable desc result.table = .ok rows)
  return result

private def write (desc : Descriptor) (rows : List (List SqlValue)) : IO Bytes :=
  match encode limits desc rows with
  | .ok wire => return wire
  | .error cause => throw (IO.userError s!"Parquet write rejected: {repr cause}")

private def groupSizes (desc : Descriptor) (wire : Bytes) (counts : List Nat) : IO Unit := do
  let .ok groups := readStream limits desc wire | throw (IO.userError "expected complete ordered groups")
  check "footer group sizes" (groups.batches.map (·.rowCount) = counts)

private def nativeChecks : IO Unit := do
  let intFirst := descriptor false
  let textFirst := descriptor true
  let wire ← write intFirst fixture
  let _ ← checkedRead intFirst wire fixture
  let reversed := fixture.map List.reverse
  let reverseWire ← write textFirst reversed
  let _ ← checkedRead textFirst reverseWire reversed
  let empty ← write textFirst []
  let _ ← checkedRead textFirst empty []
  groupSizes textFirst empty [0]
  let .ok pairs := prepareRows textFirst reversed | throw (IO.userError "expected prepared text rows")
  let groups := [batch textFirst (pairs.take 2), batch textFirst [], batch textFirst (pairs.drop 2)]
  let .ok multi := WithTimestamp.emit { readback := limits } ⟨fields textFirst, groups⟩
    | throw (IO.userError "expected annotated multigroup file")
  groupSizes textFirst multi [2, 0, 5]
  let _ ← checkedRead textFirst multi reversed
  let wrongNullability := { intFirst with text := ("名'前", false) }
  check "ordered schema refusal" ((decode limits textFirst wire).map Readback.rows = .error .schemaMismatch)
  check "nullability schema refusal"
    ((decode limits wrongNullability wire).map Readback.rows = .error .schemaMismatch)
  let fewer := { limits with primitive.maxFileRows := 6 }
  check "source row cap" (encode fewer intFirst fixture = .error (.rowLimit 6 7))
  check "incoming row cap"
    ((decode fewer intFirst wire).map Readback.rows = .error (.parquet (.fileRowLimit 6 7)))
  let short := { limits with primitive.column.maxFileBytes := wire.length - 1 }
  check "input byte cap" ((decode short intFirst wire).map Readback.rows =
    .error (.parquet (.fileByteLimit (wire.length - 1) wire.length)))
  let exact := { limits with primitive.column.maxFileBytes := wire.length }
  check "inclusive file limit" (encode exact intFirst fixture = .ok wire)
  check "malformed SQLite TEXT refusal" (encode limits intFirst [[.null, .text ⟨.utf8, ⟨#[0xc0, 0xaf]⟩⟩]] =
    .error (.result (.row 0 .invalidUtf8)))
  IO.println "SQLite TEXT Parquet native regressions passed"

private def exchange (textFirst : Bool) (input output : System.FilePath) : IO Unit := do
  let desc := descriptor textFirst
  let expected := if textFirst then fixture.map List.reverse else fixture
  let input := Bytes.mk (← IO.FS.readBinFile input)
  groupSizes desc input (if textFirst then [2, 2, 2, 1] else [3, 3, 1])
  let result ← checkedRead desc input expected
  let written ← write desc result.rows
  let _ ← checkedRead desc written expected
  IO.FS.writeBinFile output written.data

private def reject (input : System.FilePath) (error : ReadError) : IO Unit := do
  let wire := Bytes.mk (← IO.FS.readBinFile input)
  check s!"expected refusal {repr error}" ((decode limits (descriptor true) wire).map Readback.rows = .error error)

public def main : List String → IO Unit
  | [] => nativeChecks
  | ["int-first", input, output] => exchange false input output
  | ["text-first", input, output] => exchange true input output
  | ["missing-annotation", input] => reject input (.parquet (.bind 0 0 (.utf8 .missingAnnotation)))
  | ["json-annotation", input] => reject input (.parquet (.bind 0 0 (.utf8 (.logicalMember 12))))
  | ["malformed-utf8", input] => reject input (.parquet (.column 1 0 0 (.utf8 (.invalidText 1 0))))
  | _ => throw (IO.userError "expected no arguments, an order and paths, or a refusal fixture name and path")
