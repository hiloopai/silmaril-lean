module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Tests

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Tests

open Stream.Mixed.Values (Bases Batch)

private def packed (bytes : ByteArray) : KBytes :=
  (KBytes.leaf bytes.size (KBytes.leVal bytes.data.toList)).canon 4096

private def producer : KBytes :=
  packed (include_bytes
    "../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-values.arrow")

private def reordered : KBytes :=
  packed (include_bytes
    "../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-values-reordered.arrow")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def exact : Limits := {
  dictionaryBytes := 56
  work := 265
  file := {
    wireBytes := 2442, entries := 7, totalRows := 8
    ipc := { fields := 4, batches := 3, rows := 5, bodyBytes := 104, metadataBytes := 520 } } }

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def openIndex (input : KBytes) : IO (Index exact input) :=
  match readIndex exact input with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening indexed mixed dictionary values: {repr cause}")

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

private def checkReads (label : String) (input : KBytes) (bases : Bases) (batches : List Batch) : IO Unit := do
  let index ← openIndex input
  check (label ++ " schema value types, widths and signedness")
    (index.footer.fields == Stream.Mixed.Values.Tests.expected.fields)
  check (label ++ " typed bases in footer order") (index.bases == bases)
  for (batch, ordinal) in batches.zipIdx.reverse do
    checkBatch (label ++ " indexed read") (index.readBatchAt ordinal) (.ok (some batch))
  checkBatch (label ++ " absent record") (index.readBatchAt batches.length) (.ok none)
  check (label ++ " sequential observation") (index.observe == ⟨batches, none⟩)

public def run : IO Unit := do
  let expected := Stream.Mixed.Values.Tests.expected
  let first := expected.batches[0]!
  let second := expected.batches[1]!
  let third : Batch := [.plain [some (.utf8 "δ")], .dictionary [some 2] ⟨.int32, [some (.int32 2147483647)]⟩,
    .plain [some (.int32 9)], .dictionary [some 1] ⟨.utf8, [none]⟩]
  checkReads "PyArrow producer with Int32 endpoints and both null routes"
    producer expected.bases [first, second, third]
  checkReads "relocated mutation" reordered expected.bases.reverse [first, third, second]
  let index ← openIndex reordered
  check "record-footer order is independent of physical offset" (index.footer.records.map (·.offset) == [920, 392, 1544])
  check "record-footer ordinal 1 precedes both dictionary bodies physically"
    ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map (·.1) ==
      [.record 1, .dictionary 1, .record 0, .dictionary 0, .record 2])

  -- A live UInt8 index in the first physical record belongs to footer ordinal 1.
  let bad ← openIndex (patch reordered 712 1 4)
  let range : BatchError := ⟨392, .index 1 0 (.outOfBounds 0 4 4)⟩
  check "the first failed footer batch retains the preceding typed batch" (bad.observe == ⟨[first], some range⟩)
  checkBatch "the indexed refusal agrees with the first sequential error" (bad.readBatchAt 1) (.error range)
  checkBatch "a later indexed read stays independent" (bad.readBatchAt 2) (.ok (some second))
  let earlier ← openIndex (patch (patch reordered 712 1 4) 700 4 3)
  checkBatch "an earlier physical field wins in the failed record" (earlier.readBatchAt 1)
    (.error ⟨392, .column 0 (.malformed .stringOffsets)⟩)

  expectOpenError "a UTF-8 base requires three descriptors under its schema ID"
    (patch reordered 1436 4 2) (.block (.dictionary 0) 1328 (.message (.body (.malformed .batchLayout))))
  expectOpenError "typed footer rejects an unsupported dictionary value width"
    (patch reordered 2368 4 64) (.file (.footer (.unsupported .fieldInteger)))
  expectOpenError "record frame extent must match the metadata envelope even if the total fits"
    (patch (patch reordered 1984 4 296) 1992 8 48)
    (.block (.record 1) 392 (.descriptor (.malformed .metadataLength)))
  expectOpenError "record footer descriptors must not overlap base extents"
    (patch reordered 1992 8 48) (.block (.dictionary 1) 736 (.descriptor (.malformed .batchLayout)))
  expectOpenError "duplicate full bases are refused before decoding their layouts"
    (patch reordered 1392 8 0) (.block (.dictionary 1) 736 (.duplicateBase 0))
  expectOpenError "an undeclared base ID is refused in dictionary-footer order"
    (patch reordered 1392 8 7) (.block (.dictionary 0) 1328 (.unknownId 7))
  let omitted := patch (patch producer 2028 4 1) 1948 4 0
  let missing := producer.slice 0 576 ++ omitted.slice 1904 (2442 - 1904)
  expectOpenError "each declared ID requires a full base even with no records" missing (.missingBase 1)
  expectOpenError "typed bases share a padded byte cap" reordered (.block (.dictionary 1) 736 .dictionaryBytesLimit)
    { exact with dictionaryBytes := 55 }
  expectOpenError "typed bases share an entry cap" reordered (.block (.dictionary 1) 736 (.message .entryLimit))
    { exact with file.entries := 6 }
  expectOpenError "record work is charged before accessing a record body" reordered
    (.block (.record 2) 1544 .workLimit) { exact with work := 264 }
  expectOpenError "record budget is debited in footer order" reordered
    (.block (.record 2) 1544 (.message .rowLimit)) { exact with file.totalRows := 7 }
  expectOpenError "the wire cap includes footer and trailer" producer (.file .wireLimit)
    { exact with file.wireBytes := 2441 }
  check "the earlier integer-index reader still refuses Int32 dictionary values"
    (match Integer.readIndex {} producer with
     | .error (.file (.footer (.unsupported (.fieldType 2)))) => true
     | _ => false)
  IO.println "Arrow IPC V5 indexed mixed dictionary values: typed provenance, footer order and first refusal passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Tests
