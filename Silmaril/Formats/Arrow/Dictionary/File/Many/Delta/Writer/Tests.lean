module

import Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Writer.Tests

private def mixed : Input :=
  ⟨[(⟨"fruit", true, 7, true⟩, [some "été", some ""]),
    (⟨"port", true, 42, false⟩, [some "雪"]),
    (⟨"required", false, 9, false⟩, [some "fixed"])],
   [(7, [some "🍐", none]), (42, [some "Oslo"]), (7, [some "later"])],
   [[[some 4, some 2, none, some 3], [some 1, some 0, none, some 1], List.replicate 4 (some 0)],
    [[], [], []],
    [[some 1, some 3, some 0], [none, some 1, some 0], List.replicate 3 (some 0)]]⟩

private def required (rows : Nat) : Stream.Batch :=
  ⟨List.replicate rows (some 0), List.replicate rows (some "fixed")⟩

private def batches : List Stream.Many.Batch :=
  [[⟨[some 4, some 2, none, some 3], [some "later", some "🍐", none, none]⟩,
    ⟨[some 1, some 0, none, some 1], [some "Oslo", some "雪", none, some "Oslo"]⟩, required 4],
   List.replicate 3 ⟨[], []⟩,
   [⟨[some 1, some 3, some 0], [some "", none, some "été"]⟩,
    ⟨[none, some 1, some 0], [none, some "Oslo", some "雪"]⟩, required 3]]

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"dictionary list delta file writer: {repr cause}")

private def read (limits : Limits) (bytes : KBytes) : IO (Index limits bytes) :=
  match Delta.readIndex limits bytes with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"dictionary list delta file readback: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkRecord (label : String) (actual : Except Many.BatchError (Option Stream.Many.Batch))
    (expected : Option Stream.Many.Batch) : IO Unit :=
  match actual with
  | .ok batch => check label (batch == expected)
  | .error cause => throw (IO.userError s!"{label}: {repr cause}")

public def run (directory : Option System.FilePath) : IO Unit := do
  let exact : Limits := {
    deltas := 3, decodedEntries := 8, dictionaryWork := 15
    many := { dictionaryBytes := 160, work := 322, file := {
      wireBytes := 3466, entries := 8, totalRows := 7
      ipc := { metadataBytes := 640, bodyBytes := 72, fields := 3, batches := 3, rows := 4 } } } }
  let bytes ← write mixed exact
  check "all shared budgets at equality" (bytes.len == 3466 && bytes.beq (← write mixed))
  let index ← read exact bytes
  check "exact schema and update order" (index.footer.fields == mixed.fields && index.events == mixed.events)
  check "fruit indices follow both appends"
    (index.dictionaries.lookup 7 == some [some "été", some "", some "🍐", none, some "later"])
  check "other ID has its own final dictionary" (index.dictionaries.lookup 42 == some [some "雪", some "Oslo"])
  check "unmodified ID has its original base" (index.dictionaries.lookup 9 == some [some "fixed"])
  check "canonical dictionary block offsets"
    (index.footer.dictionaries.map (·.offset) == [440, 688, 928, 1168, 1416, 1656])
  check "canonical record block offsets" (index.footer.records.map (·.offset) == [1896, 2224, 2480])
  check "exact EOS and footer extents" (index.span.start == 2816 && index.span.length == 640)
  for (batch, ordinal) in batches.zipIdx.reverse do
    checkRecord "independently indexed batch" (index.readBatchAt ordinal) (some batch)
  checkRecord "absent batch" (index.readBatchAt 3) none
  check "sequential readback uses the final dictionaries" (index.observe == ⟨batches, none⟩)
  if let some path := directory then
    IO.FS.writeBinFile (path / "dictionary-file-many-deltas.arrow") bytes.toByteArray

  let onlyDictionaries := { mixed with records := [], appends := mixed.appends ++ [(7, [])] }
  let noRecords ← read {} (← write onlyDictionaries)
  check "empty append and zero records retain original events"
    (noRecords.events == onlyDictionaries.events && noRecords.dictionaries == index.dictionaries &&
      noRecords.observe == ⟨[], none⟩)
  checkRecord "no record in a dictionary-only file" (noRecords.readBatchAt 0) none
  check "strict many-field file admission still refuses delta blocks"
    (match Many.readIndex {} bytes with
    | .error (.block (.dictionary 3) 1168 (.message .delta)) => true
    | _ => false)

  expectFailure "an append must name a supplied base"
    { mixed with appends := [(99, [])] } (.dictionary 3 (.unknownId 99))
  expectFailure "duplicate schema ID cannot supply a replacement"
    { mixed with columns := mixed.columns.take 1 ++ mixed.columns } (.shape .duplicateId)
  expectFailure "out-of-range final dictionary index"
    { mixed with records := [[[some 5], [some 1], [some 0]]] }
    (.shape (.recordIndex 0 7 (.indexOutOfBounds 0 5 5)))
  expectFailure "an index cannot address a different ID's appends"
    { mixed with records := [[[some 4], [some 2], [some 0]]] }
    (.shape (.recordIndex 0 42 (.indexOutOfBounds 0 2 2)))
  expectFailure "required index column rejects null"
    { mixed with records := [[[some 4], [some 1], [none]]] }
    (.shape (.encoding (.wire (.malformed .batchLayout))))
  expectFailure "record columns have equal lengths"
    { mixed with records := [[[some 4], [], [some 0]]] }
    (.shape (.encoding (.wire (.malformed .batchLayout))))
  expectFailure "delta count spans multiple IDs" mixed (.dictionary 5 .deltaLimit) { exact with deltas := 2 }
  expectFailure "shared dictionary entry cap" mixed (.dictionary 5 (.message .entryLimit))
    { exact with many.file.entries := 7 }
  expectFailure "shared decoded entry cap includes the bases" mixed (.dictionary 5 .decodedEntriesLimit)
    { exact with decodedEntries := 7 }
  expectFailure "copy work charges the updated ID's resulting size" mixed (.dictionary 5 .dictionaryWorkLimit)
    { exact with dictionaryWork := 14 }
  expectFailure "shared dictionary body bytes" mixed (.dictionary 5 .dictionaryBytesLimit)
    { exact with many.dictionaryBytes := 159 }
  expectFailure "layout, updates, binding and records share work" mixed (.shape .workLimit)
    { exact with many.work := 321 }
  expectFailure "all record rows are charged" mixed (.shape (.encoding (.wire (.limit .totalRows))))
    { exact with many.file.totalRows := 6 }
  expectFailure "file bytes include all delta descriptors" mixed (.shape .wireLimit)
    { exact with many.file.wireBytes := 3465 }
  expectFailure "metadata cap charges the full footer" mixed (.shape (.encoding (.wire (.limit .metadataBytes))))
    { exact with many.file.ipc.metadataBytes := 639 }
  IO.println "Arrow IPC V5 indexed dictionary list delta writer: footer update order, final lookups and shared caps passed"

end Silmaril.Formats.Arrow.Dictionary.File.Many.Delta.Writer.Tests
