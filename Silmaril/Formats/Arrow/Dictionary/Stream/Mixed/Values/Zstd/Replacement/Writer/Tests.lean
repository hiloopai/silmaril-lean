module

import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer.TestFixture

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.Tests

open Values.Replacement.Writer (Input)
open Compressed.Replacement.Writer.TestFixture (input afterAppend append check checkTrace plainReference)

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
  checkTrace trace wire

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
    let plain ← plainReference trace
    IO.FS.writeBinFile (path / "typed-zstd-replacement-stream-writer.arrows") wire.toByteArray
    IO.FS.writeBinFile (path / "typed-zstd-replacement-stream-writer-plain.arrows") plain.toByteArray
  IO.println "Arrow IPC typed ZSTD replacement writer: ordered updates, active slots and exact limits passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Writer.Tests
