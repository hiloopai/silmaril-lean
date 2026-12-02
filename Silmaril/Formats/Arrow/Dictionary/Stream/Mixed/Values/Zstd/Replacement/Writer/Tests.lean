module

import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Writer.Tests

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.Tests

open Signed.Writer (RecordColumn)
open Values.Replacement.Writer (Input Step)
open Values.Replacement (Event)

private def cycles {α : Type} (pattern : List α) : List α := (List.replicate 8 pattern).flatten

private def first : List RecordColumn := Values.Lz4.Writer.Tests.input.records.headD []

private def afterAppend := first.set 1 (.indices (cycles [some 4, some 35, none, some 1]))

private def afterInt := first.set 1 (.indices (cycles [some 0, some 31, none, some 1]))

private def afterText :=
  (afterInt.set 0 (.utf8 (List.replicate 32 (some "")))).set 3 (.indices (cycles [some 1, some 0, some 0, some 1]))

private def append : Step := .dictionary 0 .append (.int32 (List.replicate 32 (some (-1))))

private def replaceInt : Step := .dictionary 0 .replace (.int32 (List.replicate 32 (some (-1))))

private def replaceText : Step :=
  .dictionary 1 .replace (.utf8 [some (String.ofList (List.replicate 64 'q')), none])

private def input : Input :=
  let shared := Values.Lz4.Writer.Tests.input
  ⟨shared.columns, shared.baseOrder,
    [.record first, append, .record afterAppend, replaceInt, .record afterInt, replaceText, .record afterText]⟩

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def tight : Limits := {
  updates := 3
  decodedEntries := 74
  generations := 1
  zstd := {
    typed.work := 7666
    typed.stream := {
      wireBytes := 4616, entries := 40, totalRows := 128
      ipc := { fields := 4, batches := 4, rows := 32, bodyBytes := 392, metadataBytes := 488 } }
    physicalBytes := 1656
    body := {
      observation := { totalRows := 202, totalCells := 586 }
      schemaNameBytes := 20, bufferBytes := 145, expandedBytes := 2115, compressedBytes := 117
      zstdWindow := 132, blocks := 9, historyWork := 0, entropyWork := 0, commandsPerBlock := 0 } } }

private def expectFailure (label : String) (supplied : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits .uniformRuns supplied with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

public def run (directory : Option System.FilePath) : IO Unit := do
  let wire ← match emit tight .uniformRuns input with
    | .ok wire => pure wire
    | .error cause => throw (IO.userError s!"emit typed ZSTD replacements under exact limits: {repr cause}")
  let .ok trace := Zstd.Replacement.read tight wire | throw (IO.userError "open typed ZSTD replacements")
  check "both schema features, ordered bases and exact modern EOS"
    (trace.advertised && trace.compressedBody && trace.fields == input.fields &&
      trace.bases.map Prod.fst == [1, 0] && trace.termination == .eos (wire.len - 8))
  let [Event.record firstTags [_, .dictionary slots ints, _, .dictionary required names],
      .dictionary 0 .append appended, .record appendTags _, .dictionary 0 .replace numbers,
      .record intTags [_, .dictionary newSlots newInts, _, .dictionary oldNameSlots oldNames],
      .dictionary 1 .replace strings, .record textTags [_, _, _, .dictionary textSlots text]] := trace.events
    | throw (IO.userError s!"expected typed replacement and record sequence: {repr trace.termination}")
  check "only a full update advances its own generation"
    ([firstTags, appendTags, intTags, textTags] ==
      [[(0, 0), (1, 0)], [(0, 0), (1, 0)], [(0, 1), (1, 0)], [(0, 1), (1, 1)]])
  check "original optional indices distinguish null slots from live null references"
    (slots.take 3 == [some 0, some 1, none] &&
      ints.cells.take 3 == [some (.int32 (-2147483648)), none, none] &&
      required[0]? == some (some 1) && names.cells[0]? == some none)
  check "the Int32 shrink leaves the UTF-8 dictionary and its slots unchanged"
    (appended == numbers && numbers.cells.length == 32 &&
      newSlots.take 4 == [some 0, some 31, none, some 1] &&
      newInts.cells.take 4 == [some (.int32 (-1)), some (.int32 (-1)), none, some (.int32 (-1))] &&
      oldNameSlots == required && oldNames == names)
  check "the UTF-8 shrink replaces only its own slots"
    (strings.cells.length == 2 && textSlots.take 4 == [some 1, some 0, some 0, some 1] &&
      text.cells.take 2 == strings.cells.reverse)

  expectFailure "future append slot is unavailable in the preceding record"
    { input with steps := [.record afterAppend, append] }
    (.planning (.baseOrRecord (.shape (.index 2 1 0 (.outOfBounds 0 4 4)))))
  expectFailure "retired index is unavailable after a shrink"
    { input with steps := input.steps.take 4 ++ [.record afterAppend] }
    (.planning (.baseOrRecord (.shape (.index 6 1 0 (.outOfBounds 1 35 32)))))
  expectFailure "wrong type for an existing replacement ID"
    { input with steps := [.dictionary 0 .replace (.utf8 [some "wrong"])] }
    (.planning (.updateType 2 0 .int32 .utf8))

  expectFailure "a replacement returns active slots but no decoded-entry credits"
    input (.planning (.update 7 (.values 1 .decodedEntriesLimit))) { tight with decodedEntries := 73 }
  expectFailure "per-ID generation cap" input (.planning (.update 5 (.generationLimit 0)))
    { tight with generations := 0 }
  expectFailure "cumulative expansion one byte short" input (.encoding (.limit 8 .expandedBytes 372 371))
    { tight with zstd.body.expandedBytes := 2114 }

  if let some path := directory then
    expectFailure "cumulative wire one byte short" input (.encoding (.limit 8 .wireBytes 560 559))
      { tight with zstd.typed.stream.wireBytes := 4615 }
    expectFailure "cumulative work one unit short" input (.encoding (.limit 8 .work 933 932))
      { tight with zstd.typed.work := 7665 }
    expectFailure "cumulative physical one byte short" input (.encoding (.limit 8 .physicalBytes 224 223))
      { tight with zstd.physicalBytes := 1655 }
    let .ok plain := Values.Replacement.Writer.emit {} input
      | throw (IO.userError "write uncompressed typed replacement reference")
    let .ok reference := Values.Replacement.read {} plain
      | throw (IO.userError "read uncompressed typed replacement reference")
    check "the uncompressed reader agrees on every typed event through EOS"
      (reference.advertised && trace.fields == reference.fields && trace.bases == reference.bases &&
        trace.events == reference.events && reference.termination == .eos (plain.len - 8))
    IO.FS.writeBinFile (path / "typed-zstd-replacement-stream-writer.arrows") wire.toByteArray
    IO.FS.writeBinFile (path / "typed-zstd-replacement-stream-writer-plain.arrows") plain.toByteArray
  IO.println "Arrow IPC typed ZSTD replacement writer: ordered updates, active slots and exact limits passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.Tests
