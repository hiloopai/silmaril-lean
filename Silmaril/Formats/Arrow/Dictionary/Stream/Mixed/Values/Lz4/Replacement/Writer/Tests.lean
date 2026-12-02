module

import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer.TestFixture

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Writer.Tests

open Values.Replacement.Writer (Input)
open Compressed.Replacement.Writer.TestFixture (input afterAppend check checkTrace plainReference)

private def tight : Limits := {
  updates := 3
  decodedEntries := 74
  generations := 1
  lz4 := {
    typed.work := 7738
    typed.stream := {
      wireBytes := 4688, entries := 40, totalRows := 128
      ipc := { fields := 4, batches := 4, rows := 32, bodyBytes := 408, metadataBytes := 488 } }
    physicalBytes := 1800
    body := { bodyBytes := 408, buffers := 9, bufferBytes := 158, compressedBytes := 52, expandedBytes := 2115 } } }

private def expectFailure (label : String) (supplied : Input) (expected : Error)
    (limits : Limits := tight) : IO Unit :=
  match emit limits .uniformRuns supplied with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

public def run (directory : Option System.FilePath) : IO Unit := do
  let wire ← match emit tight .uniformRuns input with
    | .ok wire => pure wire
    | .error cause => throw (IO.userError s!"emit typed LZ4 replacements under exact limits: {repr cause}")
  let .ok trace := Lz4.Replacement.read tight wire | throw (IO.userError "open typed LZ4 replacements")
  checkTrace trace wire

  expectFailure "retired index is unavailable after a shrink"
    { input with steps := input.steps.take 4 ++ [.record afterAppend] }
    (.planning (.baseOrRecord (.shape (.index 6 1 0 (.outOfBounds 1 35 32)))))

  expectFailure "active capacity is reusable but decode credits are cumulative"
    input (.planning (.update 7 (.values 1 .decodedEntriesLimit))) { tight with decodedEntries := 73 }
  expectFailure "cumulative expansion one byte short" input (.encoding (.limit 8 .expandedBytes 372 371))
    { tight with lz4.body.expandedBytes := 2114 }

  if let some path := directory then
    expectFailure "cumulative wire one byte short" input (.encoding (.limit 8 .wireBytes 584 583))
      { tight with lz4.typed.stream.wireBytes := 4687 }
    expectFailure "cumulative physical bodies one byte short" input (.encoding (.limit 8 .physicalBytes 256 255))
      { tight with lz4.physicalBytes := 1799 }
    expectFailure "cumulative work one unit short" input (.encoding (.limit 8 .work 957 956))
      { tight with lz4.typed.work := 7737 }
    let plain ← plainReference trace
    IO.FS.writeBinFile (path / "typed-lz4-replacement-stream-writer.arrows") wire.toByteArray
    IO.FS.writeBinFile (path / "typed-lz4-replacement-stream-writer-plain.arrows") plain.toByteArray
  IO.println "Arrow IPC typed LZ4 replacement writer: ordered updates, active slots and exact limits passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Replacement.Writer.Tests
