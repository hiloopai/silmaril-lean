module

import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer.Tests

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer.Tests

open Stream.Mixed.Integer.Writer (FieldInput)
open Stream.Mixed.Signed.Writer (RecordColumn)

private def input : Input :=
  let stream := Stream.Mixed.Integer.Writer.Tests.input
  let order := [4, 0, 1, 2, 5, 6, 3]
  ⟨order.filterMap (stream.columns[·]?), stream.records.map (fun batch => order.filterMap (batch[·]?))⟩

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"indexed mixed integer dictionary writer: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkReads (input : Input) (bytes : KBytes) (limits : Limits := {}) : IO (Index limits bytes) := do
  let some batches := reference input | throw (IO.userError "fixture expansion failed")
  let index ← match Integer.readIndex limits bytes with
    | .ok index => pure index
    | .error cause => throw (IO.userError s!"opening written indexed integer dictionaries: {repr cause}")
  check "exact schema widths, signedness and ordered bases"
    (index.footer.fields == input.fields && index.bases == input.bases)
  check "exact sequential observation" (index.observe == ⟨batches, none⟩)
  for (batch, ordinal) in batches.zipIdx.reverse do
    match index.readBatchAt ordinal with
    | .ok (some actual) =>
      check "typed batch by footer ordinal" (actual == batch)
      check "original integer slots by footer ordinal"
        (actual.map Stream.Mixed.Signed.Writer.ObservedColumn.indices? ==
          input.records[ordinal]!.map RecordColumn.indices?)
    | _ => throw (IO.userError "missing indexed integer dictionary batch")
  check "absent footer ordinal" (match index.readBatchAt batches.length with | .ok none => true | _ => false)
  return index

private def replaceFirst (column : Nat) (value : RecordColumn) : Input :=
  { input with records := [(input.records.headD []).set column value] }

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write input
  let exact : Limits := {
    dictionaryBytes := 1768
    work := 1443
    file := {
      wireBytes := 6354
      entries := 394
      totalRows := 6
      ipc := { fields := 7, batches := 3, rows := 258, bodyBytes := 1088, metadataBytes := 976 } } }
  let exactBytes ← write input exact
  check "exact file limits preserve written bytes" (bytes.beq exactBytes && exactBytes.len == 6354)
  let index ← checkReads input exactBytes exact
  check "canonical physical layout"
    ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map Prod.fst ==
      [.dictionary 0, .dictionary 1, .dictionary 2, .dictionary 3, .dictionary 4, .record 0, .record 1, .record 2])
  check "exact footer vectors and extents"
    (index.layout.schemaEnd == 800 && index.span.start == 5368 && index.span.length == 976 &&
      index.footer.dictionaries ==
        [⟨800, 216, 1088⟩, ⟨2104, 216, 560⟩, ⟨2880, 216, 32⟩, ⟨3128, 216, 48⟩, ⟨3392, 216, 40⟩] &&
      index.footer.records == [⟨3648, 464, 176⟩, ⟨4288, 464, 8⟩, ⟨4760, 464, 136⟩])
  if let some path := directory then
    IO.FS.writeBinFile (path / "mixed-integer-dictionary-writer.arrow") exactBytes.toByteArray

  let empty : Input :=
    ⟨[.plain ⟨"", false, .utf8⟩, .dictionary ⟨"empty", true, 1, false⟩ ⟨.i64, false⟩ []], []⟩
  let noRecords : Limits := { file := { entries := 0, totalRows := 0, ipc.batches := 0 } }
  let _ ← checkReads empty (← write empty noRecords) noRecords
  check "signed-only file reader keeps its previous schema profile"
    (match Signed.readIndex {} exactBytes with
     | .error (.file (.footer (.unsupported .fieldInteger))) => true
     | _ => false)

  let some (FieldInput.dictionary field indexType base) := input.columns[2]?
    | throw (IO.userError "fixture lacks the UInt8 field")
  let columns := input.columns.set 2 (.dictionary field indexType (base ++ List.replicate 128 (some "cell")))
  let atMax := { (replaceFirst 2 (.indices [some 255, none, some 0, some 128])) with columns }
  let _ ← checkReads atMax (← write atMax)
  let tooWide := { (replaceFirst 2 (.indices [some 256, none, some 0, some 128])) with columns }
  check "index 256 names a cell in the 257-entry base" (reference tooWide).isSome
  expectFailure "in-base index exceeds UInt8" tooWide (.shape (.indexWidth 0 2 0 0 ⟨.i8, false⟩ 256))
  expectFailure "a high-bit UInt64 remains representable but above its own base"
    (replaceFirst 6 (.indices [some 9223372036854775809, some 1, none, some 0]))
    (.shape (.shape (.index 0 6 1 (.outOfBounds 0 9223372036854775809 3))))
  expectFailure "UInt64 above wire width"
    (replaceFirst 6 (.indices [some 18446744073709551616, some 1, none, some 0]))
    (.shape (.indexWidth 0 6 1 0 ⟨.i64, false⟩ 18446744073709551616))
  expectFailure "signed Int8 range stays distinct from UInt8"
    (replaceFirst 5 (.indices [some 128, none, some 0, some 0]))
    (.shape (.indexWidth 0 5 4 0 ⟨.i8, true⟩ 128))
  expectFailure "required UInt32 index" (replaceFirst 4 (.indices [none, some 0, some 0, some 1]))
    (.shape (.shape Stream.Mixed.Signed.Writer.Internal.layoutError))
  expectFailure "duplicate dictionary ID" { empty with columns := empty.columns ++ empty.columns.drop 1 }
    (.shape (.shape (.shape .duplicateId)))

  expectFailure "width-dependent file work cap" input (.shape (.shape (.shape .workLimit)))
    { exact with work := 1442 }
  expectFailure "complete footer counts against wire cap" input (.shape (.shape (.shape .wireLimit)))
    { exact with file.wireBytes := 6353 }
  expectFailure "footer metadata cap" input (.shape (.shape (.shape (.encoding (.wire (.limit .metadataBytes))))))
    { exact with file.ipc.metadataBytes := 975 }
  expectFailure "dictionary bodies share one cap" input .dictionaryBytesLimit { exact with dictionaryBytes := 1767 }
  expectFailure "entries share one cap across IDs" input (.shape (.shape (.shape (.encoding .entryLimit))))
    { exact with file.entries := 393 }
  expectFailure "record cap counts the zero-row batch" input
    (.shape (.shape (.shape (.encoding (.wire (.limit .batches)))))) { exact with file.ipc.batches := 2 }
  IO.println "Arrow IPC V5 indexed mixed integer dictionary writer: exact footer, integer slots and preflight passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer.Tests
