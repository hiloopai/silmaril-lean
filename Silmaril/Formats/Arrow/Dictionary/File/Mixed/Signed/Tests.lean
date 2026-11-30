module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Tests

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed.Tests

open Stream.Mixed.Signed (Batch)

private def packed (bytes : ByteArray) : KBytes :=
  (KBytes.leaf bytes.size (KBytes.leVal bytes.data.toList)).canon 4096

private def producer : KBytes :=
  packed (include_bytes
    "../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-signed-dictionary-indices.arrow")

private def reordered : KBytes :=
  packed (include_bytes
    "../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-signed-dictionary-indices-reordered.arrow")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def exact : Limits := {
  dictionaryBytes := 1648
  work := 1291
  file := {
    wireBytes := 5106
    entries := 391
    totalRows := 6
    ipc := { fields := 6, batches := 3, rows := 258, bodyBytes := 1048 } } }

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def openIndex (input : KBytes) : IO (Index exact input) :=
  match readIndex exact input with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening indexed signed dictionary file: {repr cause}")

private def expectOpenError (label : String) (input : KBytes) (expected : OpenError)
    (limits : Limits := exact) : IO Unit :=
  match readIndex limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly opened")

private def checkBatch (label : String) (actual expected : Except BatchError (Option Batch)) :
    IO Unit :=
  check s!"{label}: expected {repr expected}, got {repr actual}" <|
    match actual, expected with
    | .ok batch, .ok wanted => batch == wanted
    | .error cause, .error wanted => cause == wanted
    | _, _ => false

private def checkReads (label : String) (input : KBytes) (order : List Nat)
    (bases : Stream.Many.Bases) : IO Unit := do
  let expected := Stream.Mixed.Signed.Tests.expected
  let index ← openIndex input
  check (label ++ " schema widths") (index.footer.fields == expected.fields)
  check (label ++ " bases in footer order") (index.bases == bases)
  let batches := order.map fun ordinal => expected.batches[ordinal]!
  for (batch, ordinal) in batches.zipIdx.reverse do
    checkBatch (label ++ " indexed read") (index.readBatchAt ordinal) (.ok (some batch))
  checkBatch (label ++ " absent record") (index.readBatchAt order.length) (.ok none)
  check (label ++ " sequential observation") (index.observe == ⟨batches, none⟩)

public def run : IO Unit := do
  let expected := Stream.Mixed.Signed.Tests.expected
  let first := expected.batches[0]!
  let empty := expected.batches[1]!
  let last := expected.batches[2]!
  checkReads "PyArrow producer" producer [0, 1, 2] expected.bases
  checkReads "relocated mutation" reordered [0, 2, 1] ([2, 0, 3, 1].map fun i => expected.bases[i]!)
  let index ← openIndex reordered
  check "records retain footer order" (index.footer.records.map (·.offset) == [2272, 552, 3528])
  check "the failing record is physically first in the relocated file"
    ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map (·.1) ==
      [.record 1, .dictionary 0, .record 0, .dictionary 1, .record 2, .dictionary 2, .dictionary 3])

  -- Footer record 1 starts at 552. Its first live eight-byte index is at 1008.
  let wide := patch reordered 1008 8 (2^32)
  let bad ← openIndex wide
  let range : BatchError := ⟨552, .index 3 1 (.outOfBounds 0 4294967296 3)⟩
  check "the Int64 error retains its whole value and preserves the first batch"
    (bad.observe == ⟨[first], some range⟩)
  checkBatch "indexed range error matches the sequential error" (bad.readBatchAt 1) (.error range)
  checkBatch "later indexed record remains independently readable" (bad.readBatchAt 2) (.ok (some empty))
  let earlier ← openIndex (patch wide 984 1 255)
  checkBatch "the earlier Int8 error precedes the Int64 error in the same record" (earlier.readBatchAt 1)
    (.error ⟨552, .index 1 0 (.negative 0 (-1))⟩)
  let narrowed ← openIndex (patch reordered 776 8 8)
  checkBatch "a signed Int64 column refuses a signed Int32 payload extent" (narrowed.readBatchAt 1)
    (.error ⟨552, .column 3 (.malformed .bodyValues)⟩)
  let hidden ← openIndex (patch reordered 1016 8 (2^63))
  check "null Int64 slots ignore the signed word" (hidden.observe == ⟨[first, last, empty], none⟩)

  expectOpenError "footer width must match the embedded schema" (patch reordered 4868 4 32)
    (.file (.schema (.malformed .schemaOrder)))
  expectOpenError "unsigned width is outside the profile" (patch reordered 4867 1 0)
    (.file (.footer (.unsupported .fieldInteger)))
  expectOpenError "wrong metadata extent even when the total fits"
    (patch (patch reordered 4440 4 392) 4448 8 96)
    (.block (.record 1) 552 (.descriptor (.malformed .metadataLength)))
  expectOpenError "duplicate base" (patch reordered 4200 8 2) (.block (.dictionary 3) 4136 (.duplicateBase 2))
  expectOpenError "undeclared base" (patch reordered 4200 8 99) (.block (.dictionary 3) 4136 (.unknownId 99))
  -- ID 1 is physically last and has the last dictionary descriptor.
  let shorter := patch reordered 4484 4 3
  let missing := reordered.slice 0 4136 ++ shorter.slice 4360 (5106 - 4360)
  expectOpenError "missing base" missing (.missingBase 1)
  expectOpenError "dictionary bytes are shared across widths" reordered
    (.block (.dictionary 3) 4136 .dictionaryBytesLimit) { exact with dictionaryBytes := 1647 }
  expectOpenError "entry cap is shared across widths" reordered
    (.block (.dictionary 3) 4136 (.message .entryLimit)) { exact with file.entries := 390 }
  expectOpenError "row cap is debited in footer order" reordered
    (.block (.record 1) 552 (.message .rowLimit)) { exact with file.totalRows := 5 }
  expectOpenError "width-based row work is debited at open" wide
    (.block (.record 1) 552 .workLimit) { exact with work := 1259 }
  expectOpenError "exact cumulative work cap" producer
    (.block (.record 2) 3872 .workLimit) { exact with work := 1290 }

  check "the existing mixed file reader still requires Int32 dictionary indices"
    (match Mixed.readIndex {} producer with
     | .error (.file (.footer (.unsupported .fieldInteger))) => true
     | _ => false)
  IO.println "Arrow IPC V5 indexed mixed signed dictionaries: footer order, exact widths and first refusal passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed.Tests
