module

import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Two.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Tests

private def mixed : Input :=
  ⟨[(⟨"étiquette", true, -13, true⟩, [some "é", none, some "", some "🍐"]),
    (⟨"place", true, 42, false⟩, [some "雪", some "Paris"]),
    (⟨"required", false, 0, false⟩, [some "fixed"]),
    (⟨"empty", true, -7, false⟩, [])],
    [-13, 42, 0, -7],
    [[[some 3, none, some 1, some 0], [some 1, some 0, none, some 0],
       List.replicate 4 (some 0), List.replicate 4 none],
     [[], [], [], []],
     [[some 0, some 2], [none, some 1], [some 0, some 0], [none, none]]]⟩

private def batches : List Batch :=
  [[⟨[some 3, none, some 1, some 0], [some "🍐", none, none, some "é"]⟩,
    ⟨[some 1, some 0, none, some 0], [some "Paris", some "雪", none, some "雪"]⟩,
    ⟨List.replicate 4 (some 0), List.replicate 4 (some "fixed")⟩,
    ⟨List.replicate 4 none, List.replicate 4 none⟩],
   List.replicate 4 ⟨[], []⟩,
   [⟨[some 0, some 2], [some "é", some ""]⟩,
    ⟨[none, some 1], [none, some "Paris"]⟩,
    ⟨[some 0, some 0], [some "fixed", some "fixed"]⟩,
    ⟨[none, none], [none, none]⟩]]

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"dictionary list stream writer: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkTrace (label : String) (input : Input) (batches : List Batch)
    (bytes : KBytes) (limits : Limits := {}) : IO Unit :=
  match Many.read limits bytes with
  | .error cause => throw (IO.userError s!"{label}: opening stream: {repr cause}")
  | .ok trace =>
    let bases := input.baseOrder.filterMap fun id => (input.bases.lookup id).map (id, ·)
    check label (trace == ⟨input.fields, bases, batches, .eos (bytes.len - 8)⟩)

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write mixed
  let exact : Limits := { work := 263, stream := {
    entries := 7, totalRows := 6, wireBytes := bytes.len, ipc := { fields := 4, batches := 3 } } }
  let exactBytes ← write mixed exact
  check "shared bounds at equality preserve emitted bytes" (exactBytes.beq bytes)
  checkTrace "ordered exact-budget round-trip" mixed batches exactBytes exact
  let permuted := { mixed with baseOrder := [0, -13, -7, 42] }
  let reordered ← write permuted exact
  checkTrace "permuted exact-budget round-trip" permuted batches reordered exact
  check "base-order choice changes frames but preserves length"
    (reordered.len == bytes.len && !reordered.beq bytes)
  if let some path := directory then
    IO.FS.writeBinFile (path / "dictionary-stream-many-schema.arrows") exactBytes.toByteArray
    IO.FS.writeBinFile (path / "dictionary-stream-many-permuted.arrows") reordered.toByteArray

  let one : Input := ⟨[(⟨"empty", true, 4, false⟩, [])], [4], []⟩
  let noRecords : Limits := { stream := { entries := 0, totalRows := 0, ipc := { batches := 0 } } }
  checkTrace "one declared empty base with no records" one [] (← write one noRecords) noRecords
  let three := { mixed with
    columns := mixed.columns.take 3, baseOrder := [42, 0, -13],
    records := mixed.records.map (·.take 3) }
  checkTrace "odd-width schema and record layout" three (batches.map (·.take 3)) (← write three)
  check "strict readers keep their existing field counts"
    (!(Stream.read {} bytes).isOk && !(Stream.Two.read {} bytes).isOk)

  expectFailure "empty schema" ⟨[], [], []⟩ .emptySchema
  expectFailure "duplicate schema IDs"
    { mixed with columns := mixed.columns ++ mixed.columns.take 1 } .duplicateId
  expectFailure "signed 64-bit ID overflow"
    { mixed with columns := [(⟨"bad", true, 2^63, false⟩, [])], baseOrder := [2^63] }
    (.encoding .dictionaryId)
  expectFailure "base order omits an ID" { mixed with baseOrder := [0, -13, -7] } .baseOrder
  expectFailure "base order repeats an ID" { mixed with baseOrder := [0, -13, -7, -13] } .baseOrder
  expectFailure "base order contains an unknown ID" { mixed with baseOrder := [0, -13, -7, 99] } .baseOrder
  expectFailure "base order has excess entries" { mixed with baseOrder := mixed.baseOrder ++ [42] } .baseOrder
  expectFailure "field cap" mixed (.encoding (.wire (.limit .fields))) { exact with stream.ipc.fields := 3 }
  expectFailure "wire cap includes EOS" mixed .wireLimit { exact with stream.wireBytes := bytes.len - 1 }
  expectFailure "shared entries at one below the exact bound" permuted (.encoding .entryLimit)
    { exact with stream.entries := 6 }
  expectFailure "shared work at one below the exact bound" permuted .workLimit { exact with work := 262 }
  expectFailure "shared row cap" mixed (.encoding (.wire (.limit .totalRows)))
    { exact with stream.totalRows := 5 }
  expectFailure "batch cap counts empty records" mixed (.encoding (.wire (.limit .batches)))
    { exact with stream.ipc.batches := 2 }
  expectFailure "per-message row cap" mixed (.encoding (.wire (.limit .rows))) { exact with stream.ipc.rows := 3 }
  expectFailure "per-message body cap" mixed (.encoding (.wire (.limit .bodyBytes)))
    { exact with stream.ipc.bodyBytes := 31 }
  expectFailure "per-message metadata cap" mixed (.encoding (.wire (.limit .metadataBytes)))
    { exact with stream.ipc.metadataBytes := 400 }
  expectFailure "record is missing an index column" { mixed with records := [[[], [], []]] }
    (.encoding (.wire (.malformed .batchLayout)))
  expectFailure "record has an extra index column" { mixed with records := [[[], [], [], [], []]] }
    (.encoding (.wire (.malformed .batchLayout)))
  expectFailure "record columns must have equal row counts"
    { mixed with records := [[[some 0], [], [some 0], [none]]] }
    (.encoding (.wire (.malformed .batchLayout)))
  expectFailure "required field rejects null index" { mixed with records := [[[some 0], [none], [none], [none]]] }
    (.encoding (.wire (.malformed .batchLayout)))
  expectFailure "index cannot borrow from the larger prior schema field"
    { permuted with records := [[[some 2], [some 2], [some 0], [none]]] }
    (.recordIndex 4 42 (.indexOutOfBounds 0 2 2))
  expectFailure "negative index reports the late batch and schema ID"
    { mixed with records := mixed.records.take 2 ++ [[[some (-1)], [none], [some 0], [none]]] }
    (.recordIndex 6 (-13) (.negativeIndex 0 (-1)))
  expectFailure "valid index into an empty base" { mixed with records := [[[some 0], [none], [some 0], [some 0]]] }
    (.recordIndex 4 (-7) (.indexOutOfBounds 0 0 0))
  IO.println "Arrow IPC V5 dictionary list writer: requested permutations, ordered readback, exact bounds and refusals passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Tests
