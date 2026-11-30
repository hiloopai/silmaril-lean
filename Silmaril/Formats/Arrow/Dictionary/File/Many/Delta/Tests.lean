module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Tests

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  .leaf bytes.size (KBytes.leVal bytes.data.toList)

private def producer : KBytes :=
  packed (include_bytes "../../../../../../../tests/formats/arrow-ipc/dictionary/file-many-dictionary-deltas.arrow")

private def reordered : KBytes :=
  packed (include_bytes "../../../../../../../tests/formats/arrow-ipc/dictionary/file-many-dictionary-deltas-reordered.arrow")

private def schemaOnly : KBytes :=
  packed (include_bytes "../../../../../../../tests/formats/arrow-ipc/dictionary/file-schema-only.arrow")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def swapBlocks (input : KBytes) (left right : Nat) : KBytes :=
  let bytes := input.slice 0 left ++ input.slice right 24 ++ input.slice (left + 24) (right - left - 24) ++
    input.slice left 24 ++ input.slice (right + 24) (input.len - right - 24)
  packed bytes.toByteArray

private def fields : List Field :=
  [⟨"fruit", true, 0, true⟩, ⟨"port", true, 1, false⟩, ⟨"required", false, 2, false⟩]

private def updates : List Update :=
  [⟨0, false, [some "été", some ""]⟩, ⟨1, false, [some "雪"]⟩, ⟨2, false, [some "fixed"]⟩,
   ⟨0, true, [some "🍐"]⟩, ⟨1, true, [some "Oslo"]⟩, ⟨0, true, [some "later"]⟩]

private def reorderedUpdates : List Update :=
  [⟨1, false, [some "雪"]⟩, ⟨0, false, [some "été", some ""]⟩, ⟨0, true, [some "later"]⟩,
   ⟨2, false, [some "fixed"]⟩, ⟨1, true, [some "Oslo"]⟩, ⟨0, true, [some "🍐"]⟩]

private def required (rows : Nat) : Stream.Batch :=
  ⟨List.replicate rows (some 0), List.replicate rows (some "fixed")⟩

private def early : Stream.Many.Batch :=
  [⟨[some 1, none, some 0], [some "", none, some "été"]⟩,
   ⟨[some 0, some 0, none], [some "雪", some "雪", none]⟩, required 3]

private def second (atTwo : String) : Stream.Many.Batch :=
  [⟨[some 2, some 0], [some atTwo, some "été"]⟩, ⟨[some 0, none], [some "雪", none]⟩, required 2]

private def third (atTwo : String) : Stream.Many.Batch :=
  [⟨[some 2, none], [some atTwo, none]⟩, ⟨[some 1, some 0], [some "Oslo", some "雪"]⟩, required 2]

private def last (atTwo atThree : String) : Stream.Many.Batch :=
  [⟨[some 3, some 2], [some atThree, some atTwo]⟩, ⟨[some 1, none], [some "Oslo", none]⟩, required 2]

private def openIndex (input : KBytes) (limits : Limits := {}) : IO (Index limits input) :=
  match readIndex limits input with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening dictionary list delta file: {repr cause}")

private def expectOpenError (label : String) (input : KBytes) (expected : OpenError)
    (limits : Limits := {}) : IO Unit :=
  match readIndex limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly opened")

private def checkBatch (label : String) (actual expected : Except Many.BatchError (Option Stream.Many.Batch)) :
    IO Unit :=
  check s!"{label}: expected {repr expected}, got {repr actual}" <|
    match actual, expected with
    | .ok batch, .ok wanted => batch == wanted
    | .error cause, .error wanted => cause == wanted
    | _, _ => false

private def checkReads (label : String) (input : KBytes) (events : List Update) (atTwo atThree : String)
    (order : List Stream.Many.Batch) (limits : Limits) : IO Unit := do
  let index ← openIndex input limits
  check (label ++ " schema and dictionary footer order") (index.footer.fields == fields && index.events == events)
  check (label ++ " final fruit") (index.dictionaries.lookup 0 == some [some "été", some "", some atTwo, some atThree])
  check (label ++ " independent port") (index.dictionaries.lookup 1 == some [some "雪", some "Oslo"])
  check (label ++ " independent required") (index.dictionaries.lookup 2 == some [some "fixed"])
  for (batch, ordinal) in order.zipIdx.reverse do
    checkBatch (label ++ " indexed batch") (index.readBatchAt ordinal) (.ok (some batch))
  checkBatch (label ++ " absent index") (index.readBatchAt order.length) (.ok none)
  check (label ++ " sequential projection") (index.observe == ⟨order, none⟩)

public def run : IO Unit := do
  let exact : Limits := {
    deltas := 3, decodedEntries := 7, dictionaryWork := 13
    many := { dictionaryBytes := 104, work := 351, file := {
      wireBytes := 3298, entries := 7, totalRows := 9
      ipc := { metadataBytes := 600, bodyBytes := 64, fields := 3, batches := 4, rows := 3 } } } }
  checkReads "PyArrow producer" producer updates "🍐" "later"
    [early, second "🍐", third "🍐", last "🍐" "later"] exact
  checkReads "relocated frames and reordered footer" reordered reorderedUpdates "later" "🍐"
    [last "later" "🍐", early, second "later", third "later"] exact
  let index ← openIndex reordered exact
  check "record order follows the record footer vector" (index.footer.records.map (·.offset) == [352, 1024, 2408, 1736])
  check "record and delta both physically precede the fruit base"
    (((Many.physicalLayout index.footer).take 2).map Prod.fst == [.record 0, .dictionary 2])

  -- Mutations below use physical offsets of the rearranged fixture.
  expectOpenError "delta requires its own ID's base despite an earlier port base" (swapBlocks reordered 2856 2880)
    (.dictionary 1 624 (.deltaWithoutBase 0))
  expectOpenError "full update after its base is a replacement" (patch reordered 691 1 0)
    (.dictionary 2 624 (.replacement 0))
  expectOpenError "undeclared update ID" (patch reordered 1400 8 99)
    (.dictionary 4 1328 (.unknownId 99))
  expectOpenError "declared ID needs a full base" schemaOnly (.file (.missingBase 0))
  expectOpenError "record extent overlaps schema" (patch reordered 2728 8 344)
    (.file (.block (.record 0) 344 (.descriptor (.malformed .batchLayout))))
  expectOpenError "delta descriptor must match its metadata envelope" (patch (patch reordered 2888 4 192) 2896 8 8)
    (.file (.block (.dictionary 2) 624 (.descriptor (.malformed .metadataLength))))

  expectOpenError "dictionary vector cap before opening descriptors" reordered
    (.file (.file (.footer (.limit .fields)))) { exact with deltas := 2 }
  expectOpenError "one shared delta count spans both IDs" reordered (.dictionary 5 2008 .deltaLimit)
    { exact with deltas := 2, many.file.ipc.fields := 4 }
  expectOpenError "padded bytes across all dictionary blocks" reordered (.dictionary 5 2008 .dictionaryBytesLimit)
    { exact with many.dictionaryBytes := 103 }
  expectOpenError "entries across IDs remain cumulative" reordered (.dictionary 5 2008 (.message .entryLimit))
    { exact with many.file.entries := 6 }
  expectOpenError "copy allowance charges each updated ID's own resulting size" reordered
    (.dictionary 5 2008 .dictionaryWorkLimit) { exact with dictionaryWork := 12 }
  expectOpenError "shared work covers every record" reordered (.file (.block (.record 3) 1736 .workLimit))
    { exact with many.work := 350 }
  let corruptBase := patch reordered 1016 1 255
  expectOpenError "invalid original base column" corruptBase
    (.dictionary 0 824 (.message (.column (.malformed .invalidUtf8))))
  expectOpenError "cumulative decode cap precedes any dictionary body decode" corruptBase
    (.dictionary 5 2008 .decodedEntriesLimit) { exact with decodedEntries := 6 }

  let bad ← openIndex (patch reordered 1272 4 4)
  let error : Many.BatchError := ⟨1024, .recordColumn 0 (.indexOutOfBounds 0 4 4)⟩
  check "first failure retains the complete earlier footer batch"
    (bad.observe == ⟨[last "later" "🍐"], some error⟩)
  checkBatch "selected failure retains record offset, ID and row" (bad.readBatchAt 1) (.error error)
  checkBatch "later selected read is independent of a prior malformed record"
    (bad.readBatchAt 2) (.ok (some (second "later")))
  check "strict many-field file reader retains delta refusal"
    (match Many.readIndex {} reordered with
    | .error (.block (.dictionary 2) 624 (.message .delta)) => true
    | _ => false)
  IO.println "Arrow IPC indexed dictionary list deltas: per-ID footer fold, original records, caps and first refusals passed"

end Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Tests
