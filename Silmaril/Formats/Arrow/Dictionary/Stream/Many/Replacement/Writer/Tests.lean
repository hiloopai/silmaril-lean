module

import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer.Tests

private def mixed : Input :=
  ⟨[(⟨"fruit", true, 7, true⟩, [some "old", some "gone", some "retired"]),
    (⟨"port", true, 42, false⟩, [some "雪", some "Port"]),
    (⟨"required", false, 9, false⟩, [some "fixed"])],
    [9, 7, 42],
    [.record [[some 2, some 0, none], [some 0, some 1, none], List.replicate 3 (some 0)],
     .dictionary 7 .replace [some "new"],
     .record [[some 0, none], [some 1, some 0], List.replicate 2 (some 0)],
     .dictionary 42 .append [some "Oslo"],
     .record [[some 0, none, some 0], [some 2, some 1, none], List.replicate 3 (some 0)],
     .dictionary 7 .append [none, some "🧪"],
     .record [[some 2, some 1, some 0], [some 2, some 0, some 1], List.replicate 3 (some 0)],
     .dictionary 7 .replace [],
     .record [[none, none], [some 1, some 2], List.replicate 2 (some 0)]]⟩

private def required (rows : Nat) : Stream.Batch :=
  ⟨List.replicate rows (some 0), List.replicate rows (some "fixed")⟩

private def events : List Event :=
  [.record [0, 0, 0] [⟨[some 2, some 0, none], [some "retired", some "old", none]⟩,
     ⟨[some 0, some 1, none], [some "雪", some "Port", none]⟩, required 3],
   .dictionary 7 .replace [some "new"],
   .record [1, 0, 0] [⟨[some 0, none], [some "new", none]⟩,
     ⟨[some 1, some 0], [some "Port", some "雪"]⟩, required 2],
   .dictionary 42 .append [some "Oslo"],
   .record [1, 0, 0] [⟨[some 0, none, some 0], [some "new", none, some "new"]⟩,
     ⟨[some 2, some 1, none], [some "Oslo", some "Port", none]⟩, required 3],
   .dictionary 7 .append [none, some "🧪"],
   .record [1, 0, 0] [⟨[some 2, some 1, some 0], [some "🧪", none, some "new"]⟩,
     ⟨[some 2, some 0, some 1], [some "Oslo", some "雪", some "Port"]⟩, required 3],
   .dictionary 7 .replace [],
   .record [2, 0, 0] [⟨[none, none], [none, none]⟩,
     ⟨[some 1, some 2], [some "Port", some "Oslo"]⟩, required 2]]

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"dictionary list replacement writer: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkTrace (label : String) (input : Input) (bytes : KBytes) (steps : List Event)
    (limits : Limits := {}) : IO Unit :=
  match Many.Replacement.read limits bytes with
  | .error cause => throw (IO.userError s!"{label}: opening stream: {repr cause}")
  | .ok trace =>
    let bases := input.baseOrder.filterMap fun id => (input.baseInput.bases.lookup id).map (id, ·)
    check label (trace == ⟨true, input.baseInput.fields, bases, steps, .eos (bytes.len - 8)⟩)

public def run (directory : Option System.FilePath) : IO Unit := do
  let defaultBytes ← write mixed
  let exact : Limits := {
    updates := 4, generations := 2, decodedEntries := 10
    many := { work := 348, stream := {
      entries := 7, totalRows := 13, wireBytes := defaultBytes.len, ipc := { batches := 5, fields := 3 } } } }
  let bytes ← write mixed exact
  check "exact shared budgets preserve bytes" (bytes.beq defaultBytes)
  checkTrace "exact feature, generation and typed readback" mixed bytes events exact
  if let some path := directory then
    IO.FS.writeBinFile (path / "dictionary-stream-many-replacement.arrows") bytes.toByteArray

  let short := { mixed with steps := mixed.steps.take 1 }
  let shortBytes ← write short { exact with updates := 0, generations := 0 }
  checkTrace "earlier batch is identical through prefix EOS" short shortBytes (events.take 1)
  check "extending steps preserves each earlier frame"
    ((shortBytes.slice 0 (shortBytes.len - 8)).beq (bytes.slice 0 (shortBytes.len - 8)))
  let reordered := { mixed with baseOrder := [7, 42, 9] }
  checkTrace "changing base frame order preserves schema-ordered events" reordered (← write reordered) events
  let onlyBases := { mixed with steps := [] }
  let baseLimits : Limits := {
    updates := 0, generations := 0, many.stream.ipc.batches := 0, decodedEntries := 6 }
  checkTrace "complete bases with no steps" onlyBases (← write onlyBases baseLimits) [] baseLimits
  let independent := { mixed with steps := mixed.steps.take 3 ++ [.dictionary 42 .replace [some "Oslo"]] }
  let oneGeneration := { exact with generations := 1 }
  checkTrace "per-ID generation allowance" independent (← write independent oneGeneration)
    (events.take 3 ++ [.dictionary 42 .replace [some "Oslo"]]) oneGeneration
  check "strict and append-only modes refuse the advertised feature"
    (match Many.read {} bytes, Many.Delta.read {} bytes with
    | .error first, .error second => first == second
    | _, _ => false)

  expectFailure "retired index after shrink"
    { mixed with steps := mixed.steps.take 2 ++ [.record [[some 2], [some 0], [some 0]]] }
    (.baseOrRecord (.recordIndex 5 7 (.indexOutOfBounds 0 2 1)))
  expectFailure "retired index after empty replacement"
    { mixed with steps := mixed.steps.take 8 ++ [.record [[none, some 0], [some 0, none], [some 0, some 0]]] }
    (.baseOrRecord (.recordIndex 11 7 (.indexOutOfBounds 1 0 0)))
  expectFailure "a later append cannot legalize an earlier index"
    { mixed with steps := mixed.steps.take 2 ++
      [.record [[some 2], [some 0], [some 0]], .dictionary 7 .append [none, none]] }
    (.baseOrRecord (.recordIndex 5 7 (.indexOutOfBounds 0 2 1)))
  expectFailure "unknown update ID" { mixed with steps := [.dictionary 99 .replace []] }
    (.update 3 (.stream (.unknownId 99)))
  expectFailure "per-ID generation budget" mixed (.update 10 (.generationLimit 7))
    { exact with generations := 1 }
  expectFailure "shared update count includes empty replacement" mixed (.update 10 .updateLimit)
    { exact with updates := 3 }
  expectFailure "initial bases debit decoded entries" mixed .baseDecodeLimit
    { exact with decodedEntries := 5 }
  expectFailure "active entry cap spans IDs" mixed (.update 8 (.values 7 (.stream .entryLimit)))
    { exact with many.stream.entries := 6 }
  expectFailure "replacement does not refund cumulative decoded entries" mixed
    (.update 8 (.values 7 .decodedEntriesLimit)) { exact with decodedEntries := 9 }
  expectFailure "replacement does not refund work" mixed (.baseOrRecord .workLimit)
    { exact with many.work := 347 }
  expectFailure "wire cap includes all updates and EOS" mixed (.baseOrRecord .wireLimit)
    { exact with many.stream.wireBytes := bytes.len - 1 }
  expectFailure "schema cap includes the feature vector" mixed
    (.baseOrRecord (.encoding (.wire (.limit .metadataBytes))))
    { exact with many.stream.ipc.metadataBytes :=
        Many.Writer.Internal.schemaSize mixed.baseInput.fields + Internal.schemaExtra - 1 }
  expectFailure "shared batch cap" mixed (.baseOrRecord (.encoding (.wire (.limit .batches))))
    { exact with many.stream.ipc.batches := 4 }
  expectFailure "shared row cap" mixed (.baseOrRecord (.encoding (.wire (.limit .totalRows))))
    { exact with many.stream.totalRows := 12 }
  expectFailure "required column rejects a null index"
    { mixed with steps := [.record [[some 0], [none], [none]]] }
    (.baseOrRecord (.encoding (.wire (.malformed .batchLayout))))
  expectFailure "caller base order must be a permutation" { mixed with baseOrder := [9, 7, 9] }
    (.baseOrRecord .baseOrder)
  IO.println "Arrow IPC V5 dictionary list replacement writer: exact snapshots, retired indices and shared limits passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer.Tests
