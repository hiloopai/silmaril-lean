module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Tests

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Tests

open Stream.Mixed.Integer (Batch)

private def packed (bytes : ByteArray) : KBytes :=
  (KBytes.leaf bytes.size (KBytes.leVal bytes.data.toList)).canon 4096

private def producer : KBytes :=
  packed (include_bytes
    "../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-integer-dictionary-indices.arrow")

private def reordered : KBytes :=
  packed (include_bytes
    "../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-integer-dictionary-indices-reordered.arrow")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def exact : Limits := {
  dictionaryBytes := 1688
  work := 1443
  file := {
    wireBytes := 5698
    entries := 394
    totalRows := 6
    ipc := { fields := 7, batches := 3, rows := 258, bodyBytes := 1048, metadataBytes := 832 } } }

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def openIndex (input : KBytes) : IO (Index exact input) :=
  match readIndex exact input with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening indexed mixed integer dictionaries: {repr cause}")

private def expectOpenError (label : String) (input : KBytes) (expected : OpenError)
    (limits : Limits := exact) : IO Unit :=
  match readIndex limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly opened")

private def checkBatch (label : String) (actual expected : Except BatchError (Option Batch)) : IO Unit :=
  check s!"{label}: expected {repr expected}, got {repr actual}" <|
    match actual, expected with
    | .ok batch, .ok wanted => batch == wanted
    | .error cause, .error wanted => cause == wanted
    | _, _ => false

private def checkReads (label : String) (input : KBytes) (order : List Nat)
    (bases : Stream.Many.Bases) : IO Unit := do
  let expected := Stream.Mixed.Integer.Tests.expected
  let index ← openIndex input
  check (label ++ " schema widths and signedness") (index.footer.fields == expected.fields)
  check (label ++ " bases in footer order") (index.bases == bases)
  let batches := order.map fun ordinal => expected.batches[ordinal]!
  for (batch, ordinal) in batches.zipIdx.reverse do
    checkBatch (label ++ " indexed read") (index.readBatchAt ordinal) (.ok (some batch))
  checkBatch (label ++ " absent record") (index.readBatchAt order.length) (.ok none)
  check (label ++ " sequential observation") (index.observe == ⟨batches, none⟩)

public def run : IO Unit := do
  let expected := Stream.Mixed.Integer.Tests.expected
  let first := expected.batches[0]!
  let empty := expected.batches[1]!
  let last := expected.batches[2]!
  checkReads "PyArrow producer, including live UInt8 128" producer [0, 1, 2] expected.bases
  checkReads "relocated mutation" reordered [0, 2, 1] ([3, 1, 0, 4, 2].map fun i => expected.bases[i]!)
  let index ← openIndex reordered
  check "selected records retain footer order" (index.footer.records.map (·.offset) == [2424, 640, 3744])
  check "the second footer record physically precedes every base"
    ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map (·.1) ==
      [.record 1, .dictionary 4, .record 0, .dictionary 2, .record 2, .dictionary 3, .dictionary 1, .dictionary 0])

  -- Footer record 1 starts at 640. Its first live UInt64 slot starts at 1144.
  let wide := patch reordered 1144 8 (2^63 + 1)
  let bad ← openIndex wide
  let range : BatchError := ⟨640, .index 3 1 (.outOfBounds 0 9223372036854775809 3)⟩
  check "the full UInt64 error preserves the first footer batch" (bad.observe == ⟨[first], some range⟩)
  checkBatch "indexed error agrees with the first sequential error" (bad.readBatchAt 1) (.error range)
  checkBatch "later selected record remains readable" (bad.readBatchAt 2) (.ok (some empty))
  let earlier ← openIndex (patch wide 1120 1 129)
  checkBatch "earlier UInt8 error wins within the same record" (earlier.readBatchAt 1)
    (.error ⟨640, .index 1 0 (.outOfBounds 0 129 129)⟩)
  let signed ← openIndex (patch reordered 1185 1 255)
  checkBatch "the signed field still sign-extends its index" (signed.readBatchAt 1)
    (.error ⟨640, .index 6 4 (.negative 1 (-1))⟩)
  let narrowed ← openIndex (patch reordered 864 8 8)
  checkBatch "UInt64 requires its full-width payload extent" (narrowed.readBatchAt 1)
    (.error ⟨640, .column 3 (.malformed .bodyValues)⟩)
  let hidden ← openIndex (patch reordered 1152 8 (2^64 - 1))
  check "null UInt64 slot hides the physical word" (hidden.observe == ⟨[first, last, empty], none⟩)

  expectOpenError "footer width must match the embedded schema" (patch reordered 5456 4 32)
    (.file (.schema (.malformed .schemaOrder)))
  expectOpenError "footer signedness must match the embedded schema" (patch reordered 5215 1 0)
    (.file (.schema (.malformed .schemaOrder)))
  expectOpenError "wrong metadata extent even when the total fits"
    (patch (patch reordered 4928 4 440) 4936 8 112)
    (.block (.record 1) 640 (.descriptor (.malformed .metadataLength)))
  expectOpenError "duplicate base" (patch reordered 1256 8 1) (.block (.dictionary 4) 1192 (.duplicateBase 1))
  expectOpenError "undeclared base" (patch reordered 1256 8 99) (.block (.dictionary 4) 1192 (.unknownId 99))
  -- Discard the last base and all records in the original physical layout.
  let shorter := patch (patch producer 4972 4 4) 4892 4 0
  let missing := producer.slice 0 3016 ++ shorter.slice 4848 (5698 - 4848)
  expectOpenError "one full base per ID is required even with zero records" missing (.missingBase 4)
  expectOpenError "dictionary bytes share one cap" reordered
    (.block (.dictionary 4) 1192 .dictionaryBytesLimit) { exact with dictionaryBytes := 1687 }
  expectOpenError "entries share one cap" reordered
    (.block (.dictionary 4) 1192 (.message .entryLimit)) { exact with file.entries := 393 }
  expectOpenError "row cap is debited in footer order" reordered
    (.block (.record 1) 640 (.message .rowLimit)) { exact with file.totalRows := 5 }
  expectOpenError "width-based record work is debited at open" wide
    (.block (.record 1) 640 .workLimit) { exact with work := 1406 }
  expectOpenError "exact cumulative work cap" producer
    (.block (.record 2) 4296 .workLimit) { exact with work := 1442 }
  expectOpenError "wire cap includes footer and trailer" producer (.file .wireLimit)
    { exact with file.wireBytes := 5697 }
  check "the signed-only file reader still refuses unsigned indices"
    (match Signed.readIndex {} producer with
     | .error (.file (.footer (.unsupported .fieldInteger))) => true
     | _ => false)
  IO.println "Arrow IPC V5 indexed mixed integer dictionaries: full unsigned slots, footer order and first refusal passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Tests
