module

import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Writer.Tests

private def input : Input :=
  ⟨[.int32 "offset" true,
    .dictionary ⟨"état", true, 7, true⟩ [some "é", none, some ""],
    .int32 "count" false,
    .dictionary ⟨"place", true, 2, false⟩ [some "雪", some "東京"]],
   [2, 7],
   [[.int32 [some (-2147483648), none, some (-1)],
     .indices [some 2, some 1, none], .int32 [some 0, some 4, some 2147483647],
     .indices [some 1, none, some 0]],
    [.int32 [], .indices [], .int32 [], .indices []],
    [.int32 [none, some (-42)], .indices [some 0, some 2], .int32 [some (-5), some 5],
     .indices [some 0, some 1]]]⟩

private def expected : List Batch :=
  [[.int32 [some (-2147483648), none, some (-1)],
    .dictionary ⟨[some 2, some 1, none], [some "", none, none]⟩,
    .int32 [some 0, some 4, some 2147483647],
    .dictionary ⟨[some 1, none, some 0], [some "東京", none, some "雪"]⟩],
   [.int32 [], .dictionary ⟨[], []⟩, .int32 [], .dictionary ⟨[], []⟩],
   [.int32 [none, some (-42)], .dictionary ⟨[some 0, some 2], [some "é", some ""]⟩,
    .int32 [some (-5), some 5], .dictionary ⟨[some 0, some 1], [some "雪", some "東京"]⟩]]

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error error => throw (IO.userError s!"mixed dictionary stream writer: {repr error}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkTrace (input : Input) (batches : List Batch) (bytes : KBytes) (limits : Limits := {}) :
    IO Unit :=
  match Mixed.read limits bytes with
  | .error cause => throw (IO.userError s!"opening written mixed stream: {repr cause}")
  | .ok trace => do
    let bases := input.baseOrder.filterMap fun id => (input.bases.lookup id).map (id, ·)
    check "exact schema, ordered bases, typed batches and EOS"
      (trace == ⟨input.fields, bases, batches, .eos (bytes.len - 8)⟩)
    check "exact original tagged columns" (trace.batches.map (List.map originalColumn) == input.records)

public def run (directory : Option System.FilePath) : IO Unit := do
  let bytes ← write input
  let exact : Limits := { work := 205, stream := {
    entries := 5, totalRows := 5, wireBytes := bytes.len, ipc := { fields := 4, batches := 3 } } }
  let exactBytes ← write input exact
  check "exact limits preserve emitted bytes" (bytes.beq exactBytes)
  checkTrace input expected exactBytes exact
  let reordered := { input with baseOrder := [7, 2] }
  let otherBytes ← write reordered exact
  check "the second base order changes the frame bytes" (!otherBytes.beq exactBytes)
  checkTrace reordered expected otherBytes exact
  if let some path := directory then
    IO.FS.writeBinFile (path / "mixed-int32-dictionary-writer.arrows") exactBytes.toByteArray

  let empty : Input :=
    ⟨[.dictionary ⟨"", true, 0, false⟩ [], .int32 "required" false], [0], []⟩
  let noRecords : Limits := { stream := { entries := 0, totalRows := 0, ipc := { batches := 0 } } }
  checkTrace empty [] (← write empty noRecords) noRecords
  let three := { input with
    columns := input.columns.take 3, baseOrder := [7], records := input.records.map (·.take 3) }
  checkTrace three (expected.map (·.take 3)) (← write three)
  check "strict dictionary readers retain their schema profiles"
    (!(Stream.read {} bytes).isOk && !(Many.read {} bytes).isOk)

  expectFailure "ordinary fields only"
    { input with columns := [.int32 "" true], baseOrder := [], records := [] } .schemaKinds
  expectFailure "dictionary fields only"
    { empty with columns := empty.columns.take 1 } .schemaKinds
  expectFailure "duplicate dictionary ID"
    { empty with columns := empty.columns ++ empty.columns.take 1 } (.shape .duplicateId)
  expectFailure "invalid signed ID"
    { empty with columns := [.int32 "" true, .dictionary ⟨"dict", true, 2^63, false⟩ []] }
    (.shape (.encoding .dictionaryId))
  for order in [[2], [2, 2], [2, 9], [2, 7, 9]] do
    expectFailure "invalid base permutation" { input with baseOrder := order } (.shape .baseOrder)
  expectFailure "field cap counts plain fields" input (.shape (.encoding (.wire (.limit .fields))))
    { exact with stream.ipc.fields := 3 }
  expectFailure "wire cap includes EOS" input (.shape .wireLimit)
    { exact with stream.wireBytes := bytes.len - 1 }
  expectFailure "entries are shared across IDs" input (.shape (.encoding .entryLimit))
    { exact with stream.entries := 4 }
  expectFailure "work accounts for the whole physical schema" input (.shape .workLimit)
    { exact with work := 204 }
  expectFailure "shared row cap" input (.shape (.encoding (.wire (.limit .totalRows))))
    { exact with stream.totalRows := 4 }
  expectFailure "batch cap counts empty records" input (.shape (.encoding (.wire (.limit .batches))))
    { exact with stream.ipc.batches := 2 }
  expectFailure "per-message metadata cap" input (.shape (.encoding (.wire (.limit .metadataBytes))))
    { exact with stream.ipc.metadataBytes := 200 }
  expectFailure "per-message body cap" input (.shape (.encoding (.wire (.limit .bodyBytes))))
    { exact with stream.ipc.bodyBytes := 32 }
  let layout : Error := .shape (.encoding (.wire (.malformed .batchLayout)))
  expectFailure "missing physical column" { input with records := [[.int32 []]] } layout
  expectFailure "extra physical column"
    { input with records := [[.int32 [], .indices [], .int32 [], .indices [], .int32 []]] } layout
  expectFailure "unequal row lengths"
    { input with records := [[.int32 [none], .indices [], .int32 [some 0], .indices [none]]] } layout
  expectFailure "required ordinary column"
    { input with records := [[.int32 [none], .indices [none], .int32 [none], .indices [none]]] } layout
  expectFailure "required dictionary index"
    { input with
      columns := input.columns.take 3 ++ [.dictionary ⟨"required", false, 2, false⟩ [some "x"]]
      records := [[.int32 [none], .indices [none], .int32 [some 0], .indices [none]]] } layout
  expectFailure "plain column rejects index input"
    { input with records := [[.indices [], .indices [], .int32 [], .indices []]] } (.columnKind 2 0)
  expectFailure "dictionary column rejects plain input"
    { input with records := [[.int32 [], .int32 [], .int32 [], .indices []]] } (.columnKind 2 1)
  expectFailure "index cannot use the larger base of the other ID"
    { input with records := [[.int32 [none], .indices [some 2], .int32 [some 0], .indices [some 2]]] }
    (.shape (.recordIndex 2 2 (.indexOutOfBounds 0 2 2)))
  expectFailure "negative dictionary index remains invalid after a valid batch"
    { input with records := input.records.take 1 ++
      [[.int32 [some (-1)], .indices [some (-1)], .int32 [some 0], .indices [none]]] }
    (.shape (.recordIndex 3 7 (.negativeIndex 0 (-1))))
  IO.println "Arrow IPC V5 mixed Int32 and dictionary stream writer: exact round-trip, permutations and refusals passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Writer.Tests
