module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.File.Many.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Many.Tests

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  .leaf bytes.size (KBytes.leVal bytes.data.toList)

private def producer : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/file-many-dictionaries.arrow")

private def reordered : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/file-many-dictionaries-reordered.arrow")

private def delta : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/file-delta.arrow")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, index) => data.set! (offset + index) byte) input.toByteArray

private def fields : List Field :=
  [⟨"fruit", true, 0, true⟩, ⟨"place", true, 1, false⟩, ⟨"required", false, 2, false⟩, ⟨"empty", true, 3, false⟩]

private def bases : Stream.Many.Bases :=
  [(0, [some "é", none, some "", some "🍐"]), (1, [some "雪", some "Paris"]), (2, [some "fixed"]), (3, [])]

private def required (rows : Nat) : Stream.Batch :=
  ⟨List.replicate rows (some 0), List.replicate rows (some "fixed")⟩

private def allNull (rows : Nat) : Stream.Batch :=
  ⟨List.replicate rows none, List.replicate rows none⟩

private def first : Stream.Many.Batch :=
  [⟨[some 3, none, some 1, some 0], [some "🍐", none, none, some "é"]⟩,
   ⟨[some 1, some 0, none, some 0], [some "Paris", some "雪", none, some "雪"]⟩, required 4, allNull 4]

private def emptyBatch : Stream.Many.Batch := List.replicate 4 (allNull 0)

private def last : Stream.Many.Batch :=
  [⟨[some 0, some 2], [some "é", some ""]⟩, ⟨[none, some 1], [none, some "Paris"]⟩, required 2, allNull 2]

private def openIndex (input : KBytes) (limits : Limits := {}) : IO (Index limits input) :=
  match readIndex limits input with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening dictionary list file: {repr cause}")

private def expectOpenError (label : String) (input : KBytes) (expected : OpenError)
    (limits : Limits := {}) : IO Unit :=
  match readIndex limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly opened")

private def checkBatch (label : String) (actual expected : Except BatchError (Option Stream.Many.Batch)) :
    IO Unit :=
  check s!"{label}: expected {repr expected}, got {repr actual}" <|
    match actual, expected with
    | .ok batch, .ok wanted => batch == wanted
    | .error cause, .error wanted => cause == wanted
    | _, _ => false

private def checkReads (label : String) (input : KBytes) (order : List Stream.Many.Batch)
    (baseIds : List Int) (limits : Limits := {}) : IO Unit := do
  let index ← openIndex input limits
  check (label ++ " schema") (index.footer.fields == fields)
  let expected := baseIds.filterMap fun id => (bases.lookup id).map (id, ·)
  check (label ++ " dictionaries") (index.bases == expected)
  for (batch, ordinal) in order.zipIdx.reverse do
    checkBatch (label ++ " indexed batch") (index.readBatchAt ordinal) (.ok (some batch))
  checkBatch (label ++ " absent index") (index.readBatchAt order.length) (.ok none)
  check (label ++ " sequential projection") (index.observe == ⟨order, none⟩)

public def run : IO Unit := do
  let exact : Limits := {
    dictionaryBytes := 88, work := 299
    file := {
      wireBytes := 2858, entries := 7, totalRows := 6,
      ipc := { bodyBytes := 88, fields := 4, batches := 3, rows := 4 } } }
  checkReads "PyArrow producer" producer [first, emptyBatch, last] [0, 1, 2, 3] exact
  checkReads "relocated frames and permuted footer" reordered [last, first, emptyBatch] [1, 3, 0, 2] exact
  let index ← openIndex reordered
  check "record vector follows footer order" (index.footer.records.map (·.offset) == [1680, 440, 1232])
  check "physical record precedes the dictionary frames"
    ((physicalLayout index.footer).map (·.1) ==
      [.record 1, .dictionary 3, .dictionary 2, .record 2, .dictionary 1, .record 0, .dictionary 0])

  -- Keep the original bases and remove the records and footer record count.
  let basesOnly := producer.slice 0 1248 ++ (patch producer 2268 4 0).slice 2224 (2858 - 2224)
  checkReads "present bases with no records" basesOnly [] [0, 1, 2, 3] { exact with file.ipc.batches := 0 }
  let schemaOnly := producer.slice 0 440 ++
    (patch (patch producer 2268 4 0) 2348 4 0).slice 2224 (2858 - 2224)
  expectOpenError "base-free carriers are outside this profile" schemaOnly (.missingBase 0)

  -- Remove the final physical base, then drop its first footer descriptor.
  let missing := reordered.slice 0 2016 ++
    ((patch reordered 2348 4 3).slice 2224 (2352 - 2224) ++
      (reordered.slice 2376 72 ++ reordered.slice 2424 (2858 - 2424)))
  expectOpenError "missing declared base" missing (.missingBase 1)
  expectOpenError "mutated undeclared ID" (patch reordered 2080 8 99)
    (.block (.dictionary 0) 2016 (.unknownId 99))
  expectOpenError "mutated duplicate base in footer order" (patch reordered 2080 8 3)
    (.block (.dictionary 1) 1496 (.duplicateBase 3))
  expectOpenError "mutated duplicate schema ID" (patch reordered 2720 8 2) (.duplicateId 2)
  expectOpenError "mutated embedded schema nullability" (patch reordered 262 1 0)
    (.file (.schema (.malformed .schemaOrder)))
  expectOpenError "dictionary delta remains unsupported" delta (.block (.dictionary 1) 520 (.message .delta))
  expectOpenError "mutated record offset overlaps schema" (patch reordered 2296 8 432)
    (.block (.record 1) 432 (.descriptor (.malformed .batchLayout)))
  expectOpenError "mutated record descriptor metadata extent" (patch (patch reordered 2280 4 296) 2288 8 40)
    (.block (.record 0) 1680 (.descriptor (.malformed .metadataLength)))
  expectOpenError "mutated EOS is a metadata envelope" (patch reordered 2228 4 8)
    (.file (.eos 2224 (.malformed .trailingBytes)))

  expectOpenError "wire cap precedes footer parsing" reordered (.file .wireLimit)
    { exact with file.wireBytes := 2857 }
  expectOpenError "dictionary vector count cap" reordered (.file (.footer (.limit .fields)))
    { exact with file.ipc.fields := 3 }
  expectOpenError "record vector count cap" reordered (.file (.footer (.limit .batches)))
    { exact with file.ipc.batches := 2 }
  expectOpenError "all bases share the entry budget" reordered (.block (.dictionary 3) 816 (.message .entryLimit))
    { exact with file.entries := 6 }
  expectOpenError "all bases share the padded byte budget" reordered (.block (.dictionary 3) 816 .dictionaryBytesLimit)
    { exact with dictionaryBytes := 87 }
  expectOpenError "all records share the row budget" reordered (.block (.record 1) 440 (.message .rowLimit))
    { exact with file.totalRows := 5 }
  expectOpenError "per-frame body cap" reordered (.block (.record 1) 440 (.message (.body (.limit .bodyBytes))))
    { exact with file.ipc.bodyBytes := 87 }
  expectOpenError "footer layout and all frame work is charged" reordered (.block (.record 2) 1232 .workLimit)
    { exact with work := 298 }

  let bad ← openIndex (patch reordered 736 4 4)
  let error : BatchError := ⟨440, .recordColumn 0 (.indexOutOfBounds 0 4 4)⟩
  check "mutated bad index leaves the first footer batch" (bad.observe == ⟨[last], some error⟩)
  checkBatch "mutated selected batch reports its column ID and row" (bad.readBatchAt 1) (.error error)
  checkBatch "later indexed read stays independent of a malformed record" (bad.readBatchAt 2) (.ok (some emptyBatch))
  let badLayout ← openIndex (patch reordered 524 4 7)
  checkBatch "mutated record buffer count fails at selected body" (badLayout.readBatchAt 1)
    (.error ⟨440, .frame (.body (.malformed .batchLayout))⟩)

  check "strict single-ID file API retains its footer admission"
    (match File.readIndex {} producer with
    | .error (.footer (.unsupported .dictionary)) => true
    | _ => false)
  IO.println "Arrow IPC indexed dictionary list files: physical and footer order, typed projection, limits and refusals passed"

end Silmaril.Formats.Arrow.Dictionary.File.Many.Tests
