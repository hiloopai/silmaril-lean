module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Tests

open Stream.Mixed.Values (Batch ObservedColumn)

private def pack (bytes : ByteArray) : KBytes := BodyCompression.Internal.pack bytes.data.toList

private def wire : KBytes :=
  pack (include_bytes
    "../../../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-value-deltas-lz4.arrow")

private def plain : KBytes :=
  pack (include_bytes
    "../../../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-value-deltas-zstd-reference.arrow")

private def relocated : KBytes :=
  pack (include_bytes
    "../../../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-value-deltas-lz4-reordered.arrow")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  pack <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def openIndex (source : KBytes) (limits : Limits := {}) : IO (Index limits source) :=
  match readIndex limits source with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening typed LZ4 delta file: {repr cause}")

private def expectError (label : String) (source : KBytes) (expected : OpenError) (limits : Limits := {}) : IO Unit :=
  match readIndex limits source with
  | .ok _ => throw (IO.userError (label ++ " unexpectedly accepted"))
  | .error cause => check s!"{label}: expected {repr expected}, got {repr cause}" (cause == expected)

private def checkReads {limits : Limits} {input : KBytes} (index : Index limits input)
    (expected : List Batch) : IO Unit := do
  check "sequential records in footer order" (index.observe == ⟨expected, none⟩)
  for (batch, ordinal) in expected.zipIdx do
    check s!"indexed record footer ordinal {ordinal}" ((index.readBatchAt ordinal).toOption == some (some batch))
  check "beyond the footer returns none" ((index.readBatchAt expected.length).toOption == some none)

private def tight : Limits := {
  typed := {
    many := {
      file := {
        entries := 148, totalRows := 512, wireBytes := 6138
        ipc := { fields := 4, batches := 4, rows := 128, bodyBytes := 592 } }
      dictionaryBytes := 512
      work := 24401 }
    deltas := 3
    decodedEntries := 148
    dictionaryWork := 218 }
  physicalBytes := 2880
  body := { bodyBytes := 592, buffers := 9, expandedBytes := 9934, compressedBytes := 492, bufferBytes := 869 } }

public def run : IO Unit := do
  let index ← openIndex wire tight
  let .ok reference := Values.Delta.readIndex {} plain
    | throw (IO.userError "open the uncompressed typed delta file")
  let expected := reference.observe.batches
  check "uncompressed reference has all four records"
    (expected.length == 4 && reference.observe.failure.isNone)
  check "genuine producer events, final values and normalized schemas"
    (index.footer.fields == reference.footer.fields && !index.footer.compressedBody &&
      index.events == reference.events && index.dictionaries == reference.dictionaries)
  checkReads index expected
  let [_, .dictionary firstIndex ints, _, .dictionary required strings] := expected.headD []
    | throw (IO.userError "mixed dictionary record shape")
  check "optional index, live null selection and required live null selection"
    (firstIndex.take 3 == [some 0, some 1, none] &&
      ints.cells.take 3 == [some (.int32 (-2147483648)), none, none] &&
      required[0]? == some (some 1) && strings.cells[0]? == some none)

  -- Reordered fixture relocates intact messages and reverses the two Int32
  -- deltas in the dictionary footer. The earliest physical record needs them.
  let moved ← openIndex relocated tight
  let [baseInt, baseText, deltaInt, deltaText, lastInt] := index.events
    | throw (IO.userError "two bases and three updates")
  check "dictionary footer order is independent of physical offsets"
    (moved.events == [baseText, baseInt, lastInt, deltaText, deltaInt] &&
      (moved.footer.dictionaries.map (·.offset)) == [2480, 3960, 1304, 4192, 2776] &&
      (moved.footer.records.map (·.offset)) == [1568, 392, 4592, 3048])
  check "per-ID footer fold reverses the same-ID append slots and preserves the other ID"
    ((moved.dictionaries.lookup 0).any (fun values =>
      values.cells == baseInt.values.cells ++ lastInt.values.cells ++ deltaInt.values.cells) &&
      moved.dictionaries.lookup 1 == index.dictionaries.lookup 1)
  let records : List Batch := moved.observe.batches
  check "moved file preserves all sequential and direct indexed reads" (records.length == 4)
  checkReads moved records
  check "footer ordinal zero survives physical relocation" (records[0]? == expected[0]?)
  let some [_, ObservedColumn.dictionary movedIndices movedInts, _, _] := records[1]?
    | throw (IO.userError "moved first physical record")
  let some [_, ObservedColumn.dictionary originalIndices originalInts, _, _] := expected[3]?
    | throw (IO.userError "original fourth record")
  check "first physical record resolves appended slots in dictionary-footer order"
    (movedIndices == originalIndices && movedIndices.take 4 == [some 66, some 113, none, some 2] &&
      movedInts.cells.take 4 == [some (.int32 2147483647), some (.int32 7), none, some (.int32 11)] &&
      originalInts.cells.take 4 == [some (.int32 11), some (.int32 (-12)), none, some (.int32 2147483647)])

  -- Damage one buffer of the first physical record, at footer ordinal one.
  let bad ← openIndex (patch relocated 720 4 0) tight
  let err : Lz4.BatchError := ⟨392, .buffer (.descriptor 0 (.frame .magic))⟩
  check "sequential failure keeps the earlier footer record" (bad.observe == ⟨records.take 1, some err⟩)
  check "direct read reports the same original record offset" (match bad.readBatchAt 1 with | .error actual => actual == err | _ => false)
  check "direct reads before and after that refusal stay available"
    ((bad.readBatchAt 0).toOption == some records[0]? &&
      (bad.readBatchAt 2).toOption == some records[2]? && (bad.readBatchAt 3).toOption == some records[3]?)

  -- Replace the last Int32 delta's bitmap with its uncompressed literal.
  let bitmap := (plain.readLE 10336 6).getD 0
  let literal := patch (patch (patch (patch wire 4464 8 14) 4512 8 (2^64 - 1)) 4520 6 bitmap) 4526 15 0
  checkReads (← openIndex literal tight) expected
  expectError "a UTF-8 delta cannot update the Int32 ID" (patch wire 3088 8 0)
    (.indexed (.body (.dictionary 3) 3016 (.typed (.stream (.frame (.body (.malformed .batchLayout)))))))
  expectError "unknown update ID" (patch wire 3088 8 99)
    (.lifecycle (.dictionary 3 3016 (.unknownId 99)))
  expectError "full replacement" (patch wire 1903 1 0) (.lifecycle (.dictionary 2 1832 (.replacement 0)))
  let early := wire.slice 0 5656 ++ wire.slice 5704 24 ++ wire.slice 5680 24 ++ wire.slice 5656 24 ++
    wire.slice 5728 (wire.len - 5728)
  expectError "delta before its base in the footer" early (.lifecycle (.dictionary 0 1832 (.deltaWithoutBase 0)))

  expectError "file wire cap precedes footer parsing" wire (.indexed (.file (.file .wireLimit)))
    { tight with typed.many.file.wireBytes := 6137 }
  check "the full-base profile still refuses the append file"
    (match Lz4.readIndex {} wire with
     | .error (.file (.block (.dictionary 2) 1832 (.message .delta))) => true
     | _ => false)
  expectError "dictionary entry allowance" wire (.lifecycle (.dictionary 4 4328 (.message .entryLimit)))
    { tight with typed.many.file.entries := 147 }
  expectError "dictionary decode allowance" wire (.lifecycle (.dictionary 4 4328 .decodedEntriesLimit))
    { tight with typed.decodedEntries := 147 }
  expectError "cumulative copy work" wire (.lifecycle (.dictionary 4 4328 .dictionaryWorkLimit))
    { tight with typed.dictionaryWork := 217 }
  expectError "cumulative dictionary bytes" wire (.lifecycle (.dictionary 4 4328 .dictionaryBytesLimit))
    { tight with typed.many.dictionaryBytes := 511 }
  expectError "cumulative physical bytes" wire (.indexed (.budget (.record 3) 4592 .physicalBytes 592 591))
    { tight with physicalBytes := 2879 }
  expectError "cumulative expanded bytes" wire (.indexed (.budget (.record 3) 4592 .expandedBytes 1620 1619))
    { tight with body.expandedBytes := 9933 }
  expectError "shared lifecycle and codec work" wire (.indexed (.budget (.record 3) 4592 .work 3446 3445))
    { tight with typed.many.work := 24400 }

  let payloadLimited ← openIndex wire { tight with body.compressedBytes := 491 }
  let payloadError : Lz4.BatchError := ⟨2104, .buffer (.compressedBytesLimit 492 491)⟩
  check "per-body compressed cap preserves the completed record prefix"
    (payloadLimited.observe == ⟨expected.take 1, some payloadError⟩)
  check "a later record remains independently readable at the lower per-body cap"
    ((payloadLimited.readBatchAt 2).toOption == some expected[2]?)

  IO.println "Arrow IPC typed LZ4 file deltas: final per-ID footer fold, exact budgets and localized record refusal passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta.Tests
