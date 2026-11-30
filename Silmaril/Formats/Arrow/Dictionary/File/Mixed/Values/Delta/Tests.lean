module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Tests

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Tests

open Stream.Mixed.Values (Batch TypedColumn)

private def packed (bytes : ByteArray) : KBytes :=
  (KBytes.leaf bytes.size (KBytes.leVal bytes.data.toList)).canon 4096

private def producer : KBytes :=
  packed (include_bytes
    "../../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-value-deltas.arrow")

private def relocated : KBytes :=
  packed (include_bytes
    "../../../../../../../../tests/formats/arrow-ipc/dictionary/file-mixed-dictionary-value-deltas-reordered.arrow")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def swapDescriptors (input : KBytes) (offset : Nat) : KBytes :=
  input.slice 0 offset ++ input.slice (offset + 24) 24 ++ input.slice offset 24 ++
    input.slice (offset + 48) (input.len - offset - 48)

private def utf8 (cells : List (Option String)) : TypedColumn :=
  ⟨.utf8, cells.map (Option.map Value.utf8)⟩

private def int32 (cells : List (Option Int32)) : TypedColumn :=
  ⟨.int32, cells.map (Option.map Value.int32)⟩

private def numericBase : Update := ⟨0, false, int32 [some (-2147483648), none]⟩
private def textBase : Update := ⟨1, false, utf8 [some "é", none]⟩
private def numericAppend : Update := ⟨0, true, int32 [some 2147483647, none]⟩
private def textAppend : Update := ⟨1, true, utf8 [some "", some "雪"]⟩
private def numericTail : Update := ⟨0, true, int32 [some (-7)]⟩

private def first : Batch :=
  [.plain (utf8 [some "α", some "", none]).cells,
   .dictionary [some 0, some 1, none] (int32 [some (-2147483648), none, none]),
   .plain (int32 [some (-1), none, some 1]).cells,
   .dictionary [some 1, some 0, some 1] (utf8 [none, some "é", none])]

private def second (numeric : List (Option Int32)) : Batch :=
  [.plain (utf8 [none, some "β"]).cells, .dictionary [some 2, some 3] (int32 numeric),
   .plain (int32 [some (-2), some 7]).cells, .dictionary [some 0, some 1] (utf8 [some "é", none])]

private def third (numeric : Option Int32) : Batch :=
  [.plain (utf8 [some "δ", some ""]).cells, .dictionary [some 1, some 2] (int32 [none, numeric]),
   .plain (int32 [some 9, some 0]).cells, .dictionary [some 3, some 2] (utf8 [some "雪", some ""])]

private def fourth (numeric : List (Option Int32)) : Batch :=
  [.plain (utf8 [some "雪", none]).cells, .dictionary [some 4, some 2] (int32 numeric),
   .plain (int32 [some (-1), none]).cells, .dictionary [some 1, some 3] (utf8 [none, some "雪"])]

private def exact : Limits := {
  deltas := 3, decodedEntries := 9, dictionaryWork := 17
  many := { dictionaryBytes := 96, work := 430, file := {
    wireBytes := 3458, entries := 9, totalRows := 9
    ipc := { fields := 4, batches := 4, rows := 3, bodyBytes := 80, metadataBytes := 616 } } } }

private def reorderedLimits : Limits := { exact with dictionaryWork := 16, many.work := 429 }

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def openIndex (input : KBytes) (limits : Limits) : IO (Index limits input) :=
  match readIndex limits input with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"opening indexed mixed dictionary value deltas: {repr cause}")

private def expectOpenError (label : String) (input : KBytes) (expected : OpenError)
    (limits : Limits := reorderedLimits) : IO Unit :=
  match readIndex limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly opened")

private def checkBatch (label : String) (actual expected : Except Values.BatchError (Option Batch)) : IO Unit :=
  check s!"{label}: expected {repr expected}, got {repr actual}" <|
    match actual, expected with
    | .ok batch, .ok wanted => batch == wanted
    | .error cause, .error wanted => cause == wanted
    | _, _ => false

private def checkReads {limits : Limits} {input : KBytes} (index : Index limits input)
    (events : List Update) (numeric : List (Option Int32)) (batches : List Batch) : IO Unit := do
  check "schema value types, index widths and signedness"
    (index.footer.fields == Stream.Mixed.Values.Tests.expected.fields)
  check "original typed bases and deltas in dictionary footer order" (index.events == events)
  check "final typed numeric dictionary" (index.dictionaries.lookup 0 == some (int32 numeric))
  check "final independent UTF-8 dictionary" (index.dictionaries.lookup 1 == some (utf8 [some "é", none, some "", some "雪"]))
  for (batch, ordinal) in batches.zipIdx.reverse do
    checkBatch "indexed record uses final dictionaries" (index.readBatchAt ordinal) (.ok (some batch))
  checkBatch "read beyond the record footer vector" (index.readBatchAt batches.length) (.ok none)
  check "sequential projection follows record footer order" (index.observe == ⟨batches, none⟩)

public def run : IO Unit := do
  let original ← openIndex producer exact
  checkReads original [numericBase, textBase, numericAppend, textAppend, numericTail]
    [some (-2147483648), none, some 2147483647, none, some (-7)]
    [first, second [some 2147483647, none], third (some 2147483647), fourth [some (-7), some 2147483647]]
  let shifted ← openIndex relocated reorderedLimits
  checkReads shifted [textBase, numericBase, numericTail, textAppend, numericAppend]
    [some (-2147483648), none, some (-7), some 2147483647, none]
    [first, fourth [none, some (-7)], second [some (-7), some 2147483647], third (some (-7))]
  check "the first physical frame after Schema is a record using a later delta"
    ((Many.physicalLayoutOf shifted.footer.dictionaries shifted.footer.records).head?.map Prod.fst == some (.record 1))

  -- Mutations below use the relocated file's absolute byte offsets.
  expectOpenError "a real UTF-8 delta frame relabeled as Int32 is refused at its original extent"
    (patch relocated 2320 8 0) (.dictionary 3 2248 (.message (.body (.malformed .batchLayout)))) {}
  expectOpenError "delta must follow its own base in footer order"
    (swapDescriptors relocated 3000) (.dictionary 1 760 (.deltaWithoutBase 0))
  expectOpenError "full update after its base is a replacement"
    (patch relocated 827 1 0) (.dictionary 2 760 (.replacement 0))
  expectOpenError "undeclared dictionary update" (patch relocated 2320 8 7) (.dictionary 3 2248 (.unknownId 7))
  expectOpenError "delta descriptor must match its exact frame metadata extent"
    (patch (patch relocated 3032 4 176) 3040 8 0)
    (.file (.block (.dictionary 2) 760 (.descriptor (.malformed .metadataLength))))
  expectOpenError "cumulative delta cap" relocated (.dictionary 4 1536 .deltaLimit)
    { reorderedLimits with deltas := 2 }
  expectOpenError "cumulative padded dictionary bytes" relocated (.dictionary 4 1536 .dictionaryBytesLimit)
    { reorderedLimits with many.dictionaryBytes := 95 }
  expectOpenError "cumulative typed entries" relocated (.dictionary 4 1536 (.message .entryLimit))
    { reorderedLimits with many.file.entries := 8 }
  expectOpenError "cumulative typed decoding work precedes even a wrong typed body" (patch relocated 2364 4 2)
    (.dictionary 4 1536 .decodedEntriesLimit) { reorderedLimits with decodedEntries := 8 }
  expectOpenError "cumulative resulting sizes account for typed copies" relocated (.dictionary 4 1536 .dictionaryWorkLimit)
    { reorderedLimits with dictionaryWork := 15 }
  expectOpenError "shared work includes record layouts and widths" relocated
    (.file (.block (.record 3) 1720 .workLimit)) { reorderedLimits with many.work := 428 }

  let bad ← openIndex (patch relocated 728 1 5) reorderedLimits
  let range : Values.BatchError := ⟨392, .index 1 0 (.outOfBounds 0 5 5)⟩
  check "sequential read retains the earlier footer batch at a localized error" (bad.observe == ⟨[first], some range⟩)
  checkBatch "selected error agrees with the sequential failure" (bad.readBatchAt 1) (.error range)
  checkBatch "a later indexed read remains independently readable"
    (bad.readBatchAt 2) (.ok (some (second [some (-7), some 2147483647])))
  check "strict typed file reader still refuses the first delta"
    (match Values.readIndex {} relocated with
     | .error (.block (.dictionary 2) 760 (.message .delta)) => true
     | _ => false)
  IO.println "Arrow IPC V5 indexed typed dictionary deltas: final footer dictionaries, exact slots, budgets and first refusal passed"

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Tests
