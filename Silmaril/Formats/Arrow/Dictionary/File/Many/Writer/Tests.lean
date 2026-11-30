module

import Silmaril.Formats.Arrow.Dictionary.File.Many.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.File.Many.Writer.Tests

private def mixed : Input :=
  ⟨[(⟨"fruit", true, 7, true⟩, [some "é", none, some "", some "🍐"]),
    (⟨"place", true, 42, false⟩, [some "雪", some "Paris"]),
    (⟨"required", false, 9, false⟩, [some "fixed"]),
    (⟨"empty", true, 5, false⟩, [])],
   [[[some 3, none, some 1, some 0], [some 1, some 0, none, some 0],
      List.replicate 4 (some 0), List.replicate 4 none],
    [[], [], [], []],
    [[some 0, some 2], [none, some 1], [some 0, some 0], [none, none]]]⟩

private def required (rows : Nat) : Stream.Batch :=
  ⟨List.replicate rows (some 0), List.replicate rows (some "fixed")⟩

private def allNull (rows : Nat) : Stream.Batch :=
  ⟨List.replicate rows none, List.replicate rows none⟩

private def batches : List Stream.Many.Batch :=
  [[⟨[some 3, none, some 1, some 0], [some "🍐", none, none, some "é"]⟩,
    ⟨[some 1, some 0, none, some 0], [some "Paris", some "雪", none, some "雪"]⟩,
    required 4, allNull 4],
   List.replicate 4 (allNull 0),
   [⟨[some 0, some 2], [some "é", some ""]⟩, ⟨[none, some 1], [none, some "Paris"]⟩,
    required 2, allNull 2]]

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"dictionary list file writer: {repr cause}")

private def read (limits : Limits) (bytes : KBytes) : IO (Index limits bytes) :=
  match Many.readIndex limits bytes with
  | .ok index => pure index
  | .error cause => throw (IO.userError s!"dictionary list file readback: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkRecord (label : String) (actual : Except BatchError (Option Stream.Many.Batch))
    (expected : Option Stream.Many.Batch) : IO Unit :=
  match actual with
  | .ok batch => check label (batch == expected)
  | .error cause => throw (IO.userError s!"{label}: {repr cause}")

public def run (directory : Option System.FilePath) : IO Unit := do
  let exact : Limits := {
    dictionaryBytes := 104, work := 299
    file := {
      entries := 7, wireBytes := 3330, totalRows := 6
      ipc := { fields := 4, batches := 3, rows := 4, bodyBytes := 96, metadataBytes := 712 } } }
  let bytes ← write mixed exact
  check "exact wire and shared work budgets" (bytes.len == 3330 && bytes.beq (← write mixed))
  let index ← read exact bytes
  check "schema and full bases" (index.footer.fields == mixed.fields && index.bases == mixed.bases)
  check "canonical dictionary descriptor offsets"
    (index.footer.dictionaries.map (·.offset) == [560, 816, 1064, 1304])
  check "canonical record descriptor offsets" (index.footer.records.map (·.offset) == [1528, 1928, 2232])
  check "exact EOS and footer extents" (index.span.start == 2608 && index.span.length == 712)
  for (batch, ordinal) in batches.zipIdx.reverse do
    checkRecord "independent indexed batch" (index.readBatchAt ordinal) (some batch)
  checkRecord "absent ordinal" (index.readBatchAt 3) none
  check "ordered reader observation" (index.observe == ⟨batches, none⟩)
  if let some path := directory then
    IO.FS.writeBinFile (path / "dictionary-file-many.arrow") bytes.toByteArray

  let onlyBases : Input := ⟨mixed.columns.take 1 |>.map fun (field, _) => (field, []), []⟩
  let baseLimits : Limits := { file.ipc.batches := 0, file.totalRows := 0, file.entries := 0, work := 17 }
  let baseIndex ← read baseLimits (← write onlyBases baseLimits)
  check "zero records with a present empty base" (baseIndex.bases == onlyBases.bases &&
    baseIndex.footer.records.isEmpty && baseIndex.observe == ⟨[], none⟩)
  checkRecord "no selected record in a base-only file" (baseIndex.readBatchAt 0) none
  expectFailure "base-only file has exact layout work" onlyBases (.shape .workLimit) { baseLimits with work := 16 }

  expectFailure "bounded field list must be nonempty" ⟨[], []⟩ (.shape .emptySchema)
  expectFailure "duplicate schema ID"
    { mixed with columns := mixed.columns.take 1 ++ mixed.columns }
    (.shape .duplicateId)
  let some (first, values) := mixed.columns.head? | throw (IO.userError "missing test field")
  expectFailure "dictionary ID fits signed Int64"
    { mixed with columns := ({ first with id := 2^63 }, values) :: mixed.columns.drop 1 }
    (.shape (.encoding .dictionaryId))
  expectFailure "record width is exact" { mixed with records := [[[], [], []]] }
    (.shape (.encoding (.wire (.malformed .batchLayout))))
  expectFailure "record columns have equal row counts"
    { mixed with records := [[[some 0], [], [some 0], [none]]] }
    (.shape (.encoding (.wire (.malformed .batchLayout))))
  expectFailure "required column rejects a null index"
    { mixed with records := [[[some 0], [none], [none], [none]]] }
    (.shape (.encoding (.wire (.malformed .batchLayout))))
  expectFailure "invalid index is localized by ordinal, schema ID and row"
    { mixed with records := mixed.records.take 2 ++ [[[some 0, some 2], [none, some 2], [some 0, some 0], [none, none]]] }
    (.shape (.recordIndex 2 42 (.indexOutOfBounds 1 2 2)))
  expectFailure "an empty base only admits null indices"
    { mixed with records := [[[none], [none], [some 0], [some 0]]] }
    (.shape (.recordIndex 0 5 (.indexOutOfBounds 0 0 0)))

  expectFailure "field cap" mixed (.shape (.encoding (.wire (.limit .fields)))) { exact with file.ipc.fields := 3 }
  expectFailure "record cap includes the empty batch" mixed (.shape (.encoding (.wire (.limit .batches))))
    { exact with file.ipc.batches := 2 }
  expectFailure "shared row cap" mixed (.shape (.encoding (.wire (.limit .totalRows)))) { exact with file.totalRows := 5 }
  expectFailure "shared entry cap" mixed (.shape (.encoding .entryLimit)) { exact with file.entries := 6 }
  expectFailure "shared padded dictionary body cap" mixed .dictionaryBytesLimit { exact with dictionaryBytes := 103 }
  expectFailure "record body cap" mixed (.shape (.encoding (.wire (.limit .bodyBytes)))) { exact with file.ipc.bodyBytes := 95 }
  expectFailure "footer metadata is charged" mixed (.shape (.encoding (.wire (.limit .metadataBytes))))
    { exact with file.ipc.metadataBytes := 711 }
  expectFailure "magic, footer and trailer consume the wire cap" mixed (.shape .wireLimit)
    { exact with file.wireBytes := 3329 }
  expectFailure "file layout is charged alongside all record work" mixed (.shape .workLimit) { exact with work := 298 }
  IO.println "Arrow IPC V5 indexed dictionary list writer: exact bases, indexed batches, descriptors and refusals passed"

end Silmaril.Formats.Arrow.Dictionary.File.Many.Writer.Tests
