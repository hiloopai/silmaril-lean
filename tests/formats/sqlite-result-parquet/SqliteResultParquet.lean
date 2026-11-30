module

import Silmaril.Formats.Sqlite.ResultInterop.Parquet.Defs
import Batteries.Data.Except

open Silmaril.Formats (Bytes)
open Silmaril.Formats.Parquet
open Silmaril.Formats.Relational.NamedTable.MixedIpc (Descriptor)
open Silmaril.Formats.Relational.NamedTable.MixedIpc.Export (rowPair)
open Silmaril.Formats.Sqlite.ResultInterop (toTable)
open Silmaril.Formats.Sqlite.ResultInterop.Parquet
open Silmaril.SQLite.Relational (SqlValue)

private def limits : WriteLimits :=
  let page : PlainV1Writer.Limits := ⟨{}, 1024, ⟨4096, 4096, ⟨4096, 16⟩, 0⟩⟩
  ⟨{ maxFileRows := 6, group := { maxFileBytes := 4096, maxValueBytes := 32 } },
    page, ⟨page, ⟨4096, 32⟩⟩⟩

private def descriptor (blobFirst : Bool) : Descriptor := ⟨blobFirst, ("序号", true), ("payload", true)⟩

private def fixture : List (List SqlValue) :=
  let blob := SqlValue.blob ⟨#[0, 255, 128, 10]⟩
  [[.integer (-2147483648), .null], [.integer 0, .blob ByteArray.empty],
   [.integer 2147483647, blob], [.null, .blob ⟨#[78]⟩], [.null, .null], [.integer 2147483647, blob]]

private def check (description : String) (holds : Prop) [Decidable holds] : IO Unit :=
  unless holds do throw (IO.userError s!"SQLite result Parquet: {description}")

private def checkedRead (desc : Descriptor) (wire : Bytes) (expected : List (List SqlValue)) :
    IO (Readback desc) := do
  let actual ← match decode limits.readback desc wire with
    | .ok value => pure value
    | .error cause => throw (IO.userError s!"Parquet read rejected: {repr cause}")
  let .ok table := toTable desc expected | throw (IO.userError "invalid SQLite test rows")
  check "SQLite storage rows" (actual.rows = expected)
  check "exact typed cells" (actual.table.map (rowPair desc) = table.map (rowPair desc))
  return actual

private def write (desc : Descriptor) (source : List (List SqlValue)) : IO Bytes :=
  match encode limits desc source with
  | .ok wire => return wire
  | .error cause => throw (IO.userError s!"Parquet export rejected: {repr cause}")

private def nativeChecks : IO Unit := do
  let standard := descriptor false
  let blobFirst := descriptor true
  let wire ← write standard fixture
  let _ ← checkedRead standard wire fixture
  let reversed := fixture.map List.reverse
  let reverseWire ← write blobFirst reversed
  let _ ← checkedRead blobFirst reverseWire reversed
  let empty ← write blobFirst []
  let _ ← checkedRead blobFirst empty []
  check "empty result is one empty group"
    (readGroups limits.readback blobFirst empty = .ok [[]])
  let required := { standard with integer := ("序号", false) }
  let requiredRows := fixture.take 3
  let requiredWire ← write required requiredRows
  let _ ← checkedRead required requiredWire requiredRows
  check "wrong physical order" ((decode limits.readback blobFirst wire).map Readback.rows = .error .schemaMismatch)
  check "wrong declared nullability" ((match decode limits.readback required wire with
    | .error (.parquet (.openFailure (.bind .int32 (.leafMismatch 0 _)))) => true
    | _ => false) = true)
  check "required NULL" (encode limits required [[.null, .null]] = .error (.result (.row 0 (.requiredNull .int32))))
  check "out of Int32 range" (encode limits standard [[.integer (-2147483649), .null]] =
    .error (.result (.row 0 (.integerOutOfRange (-2147483649)))))
  check "wrong storage class" (encode limits standard [[.integer 1, .text (.utf8 "blob")]] =
    .error (.result (.row 0 (.storageClass .blob .text))))
  let fewer := { limits.readback with maxFileRows := 5 }
  check "output row cap" (encode { limits with readback := fewer } standard fixture = .error (.rowLimit 5 6))
  check "input row cap" ((decode fewer standard wire).map Readback.rows = .error (.parquet (.fileRowLimit 5 6)))
  let smaller := { limits.readback with group.maxFileBytes := wire.length - 1 }
  check "input byte cap" ((decode smaller standard wire).map Readback.rows =
    .error (.parquet (.openFailure (.fileByteLimit (wire.length - 1) wire.length))))
  let exact := { limits.readback with group.maxFileBytes := wire.length }
  check "inclusive file budget" (encode { limits with readback := exact } standard fixture = .ok wire ∧
    (decode exact standard wire).map Readback.rows = .ok fixture)
  let tiny := { limits.readback with group.maxFileBytes := 11 }
  check "output byte cap" (encode { limits with readback := tiny } standard fixture = .error (.writer .fileLimit))
  check "truncated footer" ((match decode limits.readback standard (Bytes.ofList wire.toList.dropLast) with
    | .error (.parquet (.openFailure (.snapshot (.footer _)))) => true
    | _ => false) = true)
  IO.println "SQLite result Parquet native regressions passed"

private def exchange (blobFirst : Bool) (input output : System.FilePath) : IO Unit := do
  let desc := descriptor blobFirst
  let source := if blobFirst then fixture.map List.reverse else fixture
  let readback ← checkedRead desc ⟨← IO.FS.readBinFile input⟩ source
  let wire ← write desc readback.rows
  IO.FS.writeBinFile output wire.data

private def rejectExtra (input : System.FilePath) : IO Unit := do
  let wire := Bytes.mk (← IO.FS.readBinFile input)
  check "extra leaf in independent fixture"
    ((decode limits.readback (descriptor false) wire).map Readback.rows = .error .schemaMismatch)

public def main : List String → IO Unit
  | [] => nativeChecks
  | ["int-first", input, output] => exchange false input output
  | ["blob-first", input, output] => exchange true input output
  | ["extra", input] => rejectExtra input
  | _ => throw (IO.userError "expected no arguments, an order and input/output paths, or extra and its input path")
