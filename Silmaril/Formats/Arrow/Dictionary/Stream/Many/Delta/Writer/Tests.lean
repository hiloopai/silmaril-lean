module

import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer.Tests

private def mixed : Input :=
  ⟨[(⟨"fruit", true, 7, true⟩, [some "été", some ""]),
    (⟨"port", true, 42, false⟩, [some "雪", none]),
    (⟨"required", false, 9, false⟩, [some "fixed"])],
    [9, 7, 42],
    [.record [[some 1, none, some 0], [some 0, some 1, none], [some 0, some 0, some 0]],
     .append 7 [none, some "🍐"],
     .record [[some 3, some 2, some 0, none], [some 1, some 0, none, some 0], List.replicate 4 (some 0)],
     .append 42 [some "Oslo"],
     .record [[some 0, some 3], [some 2, some 1], [some 0, some 0]],
     .record [[], [], []],
     .append 7 [some "later"],
     .record [[some 4, none], [some 2, some 0], [some 0, some 0]]]⟩

private def required (rows : Nat) : Stream.Batch :=
  ⟨List.replicate rows (some 0), List.replicate rows (some "fixed")⟩

private def events : List Event :=
  [.record [⟨[some 1, none, some 0], [some "", none, some "été"]⟩,
     ⟨[some 0, some 1, none], [some "雪", none, none]⟩, required 3],
   .append 7 [none, some "🍐"],
   .record [⟨[some 3, some 2, some 0, none], [some "🍐", none, some "été", none]⟩,
     ⟨[some 1, some 0, none, some 0], [none, some "雪", none, some "雪"]⟩, required 4],
   .append 42 [some "Oslo"],
   .record [⟨[some 0, some 3], [some "été", some "🍐"]⟩,
     ⟨[some 2, some 1], [some "Oslo", none]⟩, required 2],
   .record [⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩],
   .append 7 [some "later"],
   .record [⟨[some 4, none], [some "later", none]⟩,
     ⟨[some 2, some 0], [some "Oslo", some "雪"]⟩, required 2]]

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (input : Input) (limits : Limits := {}) : IO KBytes :=
  match emit limits input with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"dictionary list delta writer: {repr cause}")

private def expectFailure (label : String) (input : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits input with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

private def checkTrace (label : String) (input : Input) (bytes : KBytes) (steps : List Event)
    (limits : Limits := {}) : IO Unit :=
  match Many.Delta.read limits bytes with
  | .error cause => throw (IO.userError s!"{label}: opening stream: {repr cause}")
  | .ok trace =>
    let bases := input.baseOrder.filterMap fun id => (input.baseInput.bases.lookup id).map (id, ·)
    check label (trace == ⟨input.baseInput.fields, bases, steps, .eos (bytes.len - 8)⟩)

public def run (directory : Option System.FilePath) : IO Unit := do
  let defaultBytes ← write mixed
  let exact : Limits := { deltas := 3, many := { work := 290, stream := {
    entries := 9, totalRows := 11, wireBytes := defaultBytes.len, ipc := { batches := 5, fields := 3 } } } }
  let bytes ← write mixed exact
  check "exact shared budgets preserve bytes" (bytes.beq defaultBytes)
  checkTrace "exact typed append and record readback" mixed bytes events exact
  if let some path := directory then
    IO.FS.writeBinFile (path / "dictionary-stream-many-interleaved.arrows") bytes.toByteArray

  let short := { mixed with steps := mixed.steps.take 1 }
  let shortBytes ← write short { exact with deltas := 0 }
  checkTrace "earlier typed batch is identical before extension" short shortBytes (events.take 1)
  check "extension preserves bytes up to the earlier EOS"
    ((shortBytes.slice 0 (shortBytes.len - 8)).toList == (bytes.slice 0 (shortBytes.len - 8)).toList)
  let .ok strict := Many.read {} bytes | throw (IO.userError "strict reader refused the schema")
  check "strict reader stops at the first append and preserves the first record"
    (strict.batches.length == 1 && strict.termination == .failed 4 (shortBytes.len - 8) (.frame .delta))
  let onlyBases := { mixed with steps := [] }
  checkTrace "all bases and no steps" onlyBases (← write onlyBases { exact with deltas := 0 }) []
  let emptyAppend := { mixed with steps := [.append 42 []] }
  let emptyLimits : Limits := { deltas := 1, many := { work := 129 } }
  checkTrace "empty append retains a named event with copy work charged"
    emptyAppend (← write emptyAppend emptyLimits) [.append 42 []] emptyLimits
  expectFailure "empty append still charges the active copy" emptyAppend (.baseOrRecord .workLimit)
    { emptyLimits with many.work := 128 }

  expectFailure "earlier port index cannot use a later append or the fruit append"
    { mixed with steps := mixed.steps.take 2 ++
      [.record [[some 3], [some 2], [some 0]]] ++ mixed.steps.drop 3 }
    (.baseOrRecord (.recordIndex 5 42 (.indexOutOfBounds 0 2 2)))
  expectFailure "new index equal to its active dictionary size"
    { mixed with steps := [.append 42 [some "Oslo"], .record [[some 0], [some 3], [some 0]]] }
    (.baseOrRecord (.recordIndex 4 42 (.indexOutOfBounds 0 3 3)))
  expectFailure "unknown append ID" { mixed with steps := [.append 99 [some "unknown"]] }
    (.unknownId 3 99)
  expectFailure "base order must list each ID once" { mixed with baseOrder := [9, 7, 9] }
    (.baseOrRecord .baseOrder)
  expectFailure "shared entries span both updated IDs" mixed (.baseOrRecord (.encoding .entryLimit))
    { exact with many.stream.entries := 7 }
  expectFailure "work charges appends, records and EOS" mixed (.baseOrRecord .workLimit)
    { exact with many.work := 289 }
  expectFailure "wire bytes charge appends and EOS" mixed (.baseOrRecord .wireLimit)
    { exact with many.stream.wireBytes := bytes.len - 1 }
  expectFailure "delta count spans IDs" mixed (.deltaLimit 9) { exact with deltas := 2 }
  expectFailure "batch count includes the empty record" mixed (.baseOrRecord (.encoding (.wire (.limit .batches))))
    { exact with many.stream.ipc.batches := 4 }
  expectFailure "cumulative record row limit" mixed (.baseOrRecord (.encoding (.wire (.limit .totalRows))))
    { exact with many.stream.totalRows := 10 }
  expectFailure "required column rejects a null index"
    { mixed with steps := [.record [[some 0], [none], [none]]] }
    (.baseOrRecord (.encoding (.wire (.malformed .batchLayout))))
  expectFailure "record columns have equal row counts"
    { mixed with steps := [.record [[some 0], [], [some 0]]] }
    (.baseOrRecord (.encoding (.wire (.malformed .batchLayout))))
  IO.println "Arrow IPC V5 dictionary list append writer: typed frame snapshots, prefix, exact limits and future-index refusal passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer.Tests
