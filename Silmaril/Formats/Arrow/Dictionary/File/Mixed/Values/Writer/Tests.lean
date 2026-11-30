module

import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Tests
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Tests

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Writer.Tests

open Stream.Mixed.Values.Writer (FieldInput)
open Stream.Mixed.Signed.Writer (RecordColumn)

private def input : Input :=
  let stream := Stream.Mixed.Values.Writer.Tests.input
  ⟨stream.columns, stream.records ++ [[.utf8 [some "δ"], .indices [some 2],
    .int32 [some 9], .indices [some 1]]]⟩

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"indexed mixed dictionary value writer: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkReads (input : Input) (bytes : KBytes) (limits : Limits := {}) : IO (Index limits bytes) := do
  let some batches := reference input | throw (IO.userError "fixture expansion failed")
  let index ← match Values.readIndex limits bytes with
    | .ok index => pure index
    | .error cause => throw (IO.userError s!"opening written indexed dictionary values: {repr cause}")
  check "exact schema, signedness and ordered typed bases"
    (index.footer.fields == input.fields && index.bases == input.bases)
  check "exact sequential typed observation" (index.observe == ⟨batches, none⟩)
  for (batch, ordinal) in batches.zipIdx.reverse do
    match index.readBatchAt ordinal with
    | .ok (some actual) =>
      check "typed batch by footer ordinal" (actual == batch)
      check "original optional index slots by footer ordinal"
        (actual.map Stream.Mixed.Values.Writer.ObservedColumn.indices? ==
          input.records[ordinal]!.map RecordColumn.indices?)
    | _ => throw (IO.userError "missing indexed dictionary value batch")
  check "absent footer ordinal" (match index.readBatchAt batches.length with | .ok none => true | _ => false)
  return index

private def replaceFirst (column : Nat) (value : RecordColumn) : Input :=
  { input with records := [(input.records.headD []).set column value] }

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write input
  let exact : Limits := {
    dictionaryBytes := 56
    work := 265
    file := {
      wireBytes := 2762, entries := 7, totalRows := 8
      ipc := { fields := 4, batches := 3, rows := 5, bodyBytes := 112, metadataBytes := 576 } } }
  let exactBytes ← write input exact
  check "exact file limits preserve emitted bytes" (bytes.beq exactBytes && bytes.len == 2762)
  let index ← checkReads input exactBytes exact
  check "typed values and both null routes agree with the independent producer"
    (index.observe.batches.take 2 == Stream.Mixed.Values.Tests.expected.batches)
  check "canonical physical layout keeps bases then records in footer order"
    ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map Prod.fst ==
      [.dictionary 0, .dictionary 1, .record 0, .record 1, .record 2])
  check "exact footer descriptors and extents"
    (index.layout.schemaEnd == 472 && index.span.start == 2176 && index.span.length == 576 &&
      index.footer.dictionaries == [⟨472, 200, 24⟩, ⟨696, 216, 32⟩] &&
      index.footer.records == [⟨944, 320, 112⟩, ⟨1376, 320, 80⟩, ⟨1776, 320, 72⟩])
  if let some path := directory then
    IO.FS.writeBinFile (path / "mixed-dictionary-values-writer.arrow") exactBytes.toByteArray

  let some (FieldInput.dictionary field kind encoding _) := input.columns[1]?
    | throw (IO.userError "fixture lacks the Int32 dictionary")
  let wrong := input.columns.set 1 (.dictionary field kind encoding (.utf8 [some "0"]))
  expectFailure "wrong typed base under the right schema ID"
    { input with columns := wrong } (.shape (.baseType 0 .int32 .utf8))
  expectFailure "required index rejects a null slot with a nullable base"
    (replaceFirst 3 (.indices [none, some 0, some 2, some 0, some 1]))
    (.shape (.shape Stream.Mixed.Signed.Writer.Internal.layoutError))
  let longBase := List.replicate 257 (some (0 : Int32))
  let tooWide := { (replaceFirst 1 (.indices [some 256, some 1, none, some 2, some 3])) with
    columns := input.columns.set 1 (.dictionary field kind encoding (.int32 longBase)) }
  check "out-of-width 256 still names a real dictionary cell" (reference tooWide).isSome
  expectFailure "in-base index exceeds UInt8" tooWide (.shape (.indexWidth 0 1 0 0 encoding 256))
  expectFailure "representable live index above its own base"
    (replaceFirst 1 (.indices [some 4, some 1, none, some 2, some 3]))
    (.shape (.shape (.index 0 1 0 (.outOfBounds 0 4 4))))

  expectFailure "padded body cap is shared by typed bases" input .dictionaryBytesLimit
    { exact with dictionaryBytes := 55 }
  expectFailure "entry cap is shared by typed bases" input (.shape (.shape (.shape (.encoding .entryLimit))))
    { exact with file.entries := 6 }
  expectFailure "footer metadata has its own exact extent" input
    (.shape (.shape (.shape (.encoding (.wire (.limit .metadataBytes)))))) { exact with file.ipc.metadataBytes := 575 }
  expectFailure "file work includes both footer vectors" input (.shape (.shape (.shape .workLimit)))
    { exact with work := 264 }
  expectFailure "whole file cap includes footer and trailer" input (.shape (.shape (.shape .wireLimit)))
    { exact with file.wireBytes := 2761 }

  let empty : Input := ⟨[.dictionary field kind encoding (.int32 [])], []⟩
  let noRecords : Limits := { file := { entries := 0, totalRows := 0, ipc.batches := 0 } }
  let _ ← checkReads empty (← write empty noRecords) noRecords
  expectFailure "duplicate dictionary IDs are refused"
    { empty with columns := empty.columns ++ empty.columns } (.shape (.shape (.shape .duplicateId)))
  IO.println "Arrow IPC V5 indexed mixed dictionary value writer: typed bases, exact footer, slots and preflight passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Writer.Tests
