module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Tests

open Stream.Mixed.Utf8 (Batch ObservedColumn)

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  .leaf bytes.size (KBytes.leVal bytes.data.toList)

private def producer : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-utf8-int32.arrow")

private def reordered : KBytes :=
  packed (include_bytes
    "../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-utf8-int32-reordered.arrow")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, index) => data.set! (offset + index) byte) input.toByteArray

private def fields : List MixedFlatField :=
  [.plain ⟨"label", true, .utf8⟩, .dictionary ⟨"fruit", true, 0, true⟩,
   .plain ⟨"count", true, .int32⟩, .plain ⟨"note", false, .utf8⟩,
   .dictionary ⟨"port", false, 1, false⟩, .plain ⟨"required", false, .int32⟩]

private def bases : Stream.Many.Bases :=
  [(0, [some "été", none, some "🍐"]), (1, [some "雪", some "Paris"])]

private def plainUtf8 (values : List (Option String)) : ObservedColumn :=
  .plain (values.map (Option.map Value.utf8))

private def plainInt32 (values : List (Option Int32)) : ObservedColumn :=
  .plain (values.map (Option.map Value.int32))

private def first : Batch :=
  [plainUtf8 [some "", none, some "α", some "🍐"],
   .dictionary ⟨[some 2, none, some 1, some 0], [some "🍐", none, none, some "été"]⟩,
   plainInt32 [some (-1), none, some 17, some (-2147483648)],
   plainUtf8 [some "雪", some "", some "東京", some "é"],
   .dictionary ⟨[some 1, some 0, some 1, some 0], [some "Paris", some "雪", some "Paris", some "雪"]⟩,
   plainInt32 [some 0, some (-8), some 12, some 2147483647]]

private def emptyBatch : Batch :=
  [.plain [], .dictionary ⟨[], []⟩, .plain [], .plain [], .dictionary ⟨[], []⟩, .plain []]

private def last : Batch :=
  [plainUtf8 [none, some "été"], .dictionary ⟨[some 0, some 2], [some "été", some "🍐"]⟩,
   plainInt32 [some 7, some (-10)], plainUtf8 [some "", some "β"],
   .dictionary ⟨[some 1, some 0], [some "Paris", some "雪"]⟩, plainInt32 [some 9, some 0]]

private def openIndex (input : KBytes) (limits : Limits := {}) : IO (Index limits input) :=
  match readIndex limits input with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening indexed mixed dictionary file: {repr cause}")

private def expectOpenError (label : String) (input : KBytes) (expected : OpenError)
    (limits : Limits := {}) : IO Unit :=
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

private def checkReads (label : String) (input : KBytes) (order : List Batch)
    (expectedBases : Stream.Many.Bases) (limits : Limits) : IO Unit := do
  let index ← openIndex input limits
  check (label ++ " schema") (index.footer.fields == fields)
  check (label ++ " bases in footer order") (index.bases == expectedBases)
  for (batch, ordinal) in order.zipIdx.reverse do
    checkBatch (label ++ " indexed read") (index.readBatchAt ordinal) (.ok (some batch))
  checkBatch (label ++ " out-of-range index") (index.readBatchAt order.length) (.ok none)
  check (label ++ " sequential observation") (index.observe == ⟨order, none⟩)

public def run : IO Unit := do
  let exact : Limits := {
    dictionaryBytes := 64
    work := 339
    file := {
      wireBytes := 3074
      entries := 5
      totalRows := 6
      ipc := { fields := 6, batches := 3, rows := 4, bodyBytes := 160 } } }
  checkReads "PyArrow producer" producer [first, emptyBatch, last] bases exact
  checkReads "relocated mutation" reordered [first, last, emptyBatch] bases.reverse exact
  let index ← openIndex reordered exact
  check "record ordinals refer to the original footer vector"
    ((index.footer.records.map (·.offset)) == [1224, 504, 1800])
  check "a record physically precedes every base"
    ((Many.physicalLayoutOf index.footer.dictionaries index.footer.records).map (·.1) ==
      [.record 1, .dictionary 1, .record 0, .record 2, .dictionary 0])

  -- The selected body's note field has descriptor 8 at body offset 48.
  -- Its second offset now exceeds the two data bytes in the field.
  let bad ← openIndex (patch reordered 972 4 3) exact
  let badOffset : BatchError := ⟨504, .column 3 (.malformed .stringOffsets)⟩
  check "bad offset preserves the first footer batch" (bad.observe == ⟨[first], some badOffset⟩)
  checkBatch "the selected read agrees at the first failure" (bad.readBatchAt 1) (.error badOffset)
  checkBatch "later indexed read remains independent" (bad.readBatchAt 2) (.ok (some emptyBatch))
  let badIndex ← openIndex (patch reordered 992 4 2) exact
  checkBatch "dictionary index failure identifies its schema field and ID" (badIndex.readBatchAt 1)
    (.error ⟨504, .index 4 1 (.indexOutOfBounds 0 2 2)⟩)
  let badLayout ← openIndex (patch reordered 588 4 13) exact
  checkBatch "mixed buffer count is checked on selected decode" (badLayout.readBatchAt 1)
    (.error ⟨504, .stream (.frame (.body (.malformed .batchLayout)))⟩)

  expectOpenError "malformed footer version" (patch reordered 2462 2 3)
    (.file (.footer (.unsupported (.metadataVersion 3))))
  expectOpenError "plain UTF-8 footer field disagrees with embedded schema" (patch reordered 3026 1 0)
    (.file (.schema (.malformed .schemaOrder)))
  expectOpenError "footer repeats a dictionary ID" (patch reordered 2776 8 0) (.duplicateId 0)
  expectOpenError "footer record extent overlaps a dictionary" (patch reordered 2480 8 1216)
    (.block (.record 0) 1216 (.descriptor (.malformed .batchLayout)))
  expectOpenError "footer record metadata extent disagrees with its envelope"
    (patch (patch reordered 2512 4 408) 2520 8 96)
    (.block (.record 1) 504 (.descriptor (.malformed .metadataLength)))
  expectOpenError "wrong footer EOS" (patch reordered 2436 4 8)
    (.file (.eos 2432 (.malformed .trailingBytes)))

  -- The last physical frame is ID 1. Drop it and retain only ID 0's
  -- descriptor in the dictionary vector, keeping EOS and the footer.
  let shortenedFooter := patch (patch (patch (patch reordered 2556 4 1) 2560 8 1008) 2568 4 176) 2576 8 40
  let missing := reordered.slice 0 2224 ++ shortenedFooter.slice 2432 (3074 - 2432)
  expectOpenError "missing full base" missing (.missingBase 1)
  expectOpenError "duplicate full base" (patch reordered 2288 8 0)
    (.block (.dictionary 1) 1008 (.duplicateBase 0))
  expectOpenError "undeclared dictionary ID" (patch reordered 2288 8 99)
    (.block (.dictionary 0) 2224 (.unknownId 99))

  expectOpenError "wire cap" reordered (.file .wireLimit) { exact with file.wireBytes := 3073 }
  expectOpenError "mixed schema field cap" reordered (.file (.footer (.limit .fields)))
    { exact with file.ipc.fields := 5 }
  expectOpenError "record vector cap counts the empty batch" reordered (.file (.footer (.limit .batches)))
    { exact with file.ipc.batches := 2 }
  expectOpenError "shared base entry cap" reordered (.block (.dictionary 1) 1008 (.message .entryLimit))
    { exact with file.entries := 4 }
  expectOpenError "shared padded dictionary byte cap" reordered (.block (.dictionary 1) 1008 .dictionaryBytesLimit)
    { exact with dictionaryBytes := 63 }
  expectOpenError "record body cap" reordered (.block (.record 0) 1224 (.message (.body (.limit .bodyBytes))))
    { exact with file.ipc.bodyBytes := 159 }
  expectOpenError "shared row cap follows footer order" reordered (.block (.record 1) 504 (.message .rowLimit))
    { exact with file.totalRows := 5 }
  expectOpenError "shared structural work cap" reordered (.block (.record 2) 1800 .workLimit)
    { exact with work := 338 }

  check "dictionary-only file reader retains its field profile"
    (match Many.readIndex {} producer with
     | .error (.file (.footer (.unsupported .dictionary))) => true
     | _ => false)
  IO.println "Arrow IPC V5 indexed mixed dictionary file: original field spans, footer order and localized refusals passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Tests
