module

import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Writer.Tests

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer.Tests

open Values.Delta.Writer (Input Step)
open Values.Zstd.Delta (Limits Trace)
open Values.Zstd.Writer (Policy)

private def initial := Values.Lz4.Writer.Tests.input

private def first : List Signed.Writer.RecordColumn := initial.records.headD []

private def numeric : Step := .append 0 (.int32 (List.replicate 32 (some (-1))))
private def text : Step := .append 1 (.utf8 [some (String.ofList (List.replicate 64 'z')), none, some ""])

private def middle := first.set 1 (.indices ((List.replicate 8 [some 4, some 35, none, some 1]).flatten))
private def last :=
  (middle.set 0 (.utf8 (List.replicate 32 (some "")))).set 3
    (.indices ((List.replicate 8 [some 4, some 5, some 6, some 1]).flatten))

public def input : Input :=
  ⟨initial.columns, initial.baseOrder, [.record first, numeric, .record middle, text, .record last]⟩

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def write (source : Input) (limits : Limits := {}) (policy : Policy := .uniformRuns) : IO KBytes :=
  match emit limits policy source with
  | .ok wire => pure wire
  | .error cause => throw (IO.userError s!"typed ZSTD delta writer: {repr cause}")

private def observe (wire : KBytes) (limits : Limits := {}) : IO Trace :=
  match Zstd.Delta.read limits wire with
  | .ok seen => pure seen
  | .error cause => throw (IO.userError s!"opening written typed ZSTD deltas: {repr cause}")

private def expectFailure (label : String) (source : Input) (expected : Error)
    (limits : Limits := {}) : IO Unit :=
  match emit limits .uniformRuns source with
  | .error actual => check s!"{label}: expected {repr expected}, got {repr actual}" (actual == expected)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly emitted bytes")

public def run (directory : Option System.FilePath) : IO Unit := do
  let wire ← write input
  let tight : Limits := {
    deltas := 2
    zstd := {
      typed.work := 5763
      typed.stream := {
        entries := 43
        totalRows := 96
        wireBytes := wire.len
        ipc := { fields := 4, batches := 3, rows := 32, bodyBytes := 392 } }
      physicalBytes := 1224
      body := {
        observation := { totalRows := 139, totalCells := 427 }
        schemaNameBytes := 20
        bufferBytes := 145
        expandedBytes := 1575
        compressedBytes := 91
        zstdWindow := 132
        blocks := 7
        historyWork := 0
        entropyWork := 0
        commandsPerBlock := 0 } } }
  let exact ← write input tight
  check "exact cumulative limits preserve the emitted bytes" (exact.beq wire)
  let trace ← observe exact tight
  let .ok raw := Values.Delta.Writer.emit {} input | throw (IO.userError "write uncompressed reference")
  let .ok reference := Values.Delta.read {} raw | throw (IO.userError "read uncompressed reference")
  check "ordered typed bases, appends and records match the uncompressed reference through EOS"
    (trace.fields == input.fields && trace.fields == reference.fields &&
      trace.bases.map Prod.fst == [1, 0] && trace.bases == reference.bases &&
      trace.events == reference.events && trace.termination == .eos (wire.len - 8))
  let earlier ← observe (← write { input with steps := input.steps.take 3 })
  check "later appends preserve earlier record observations"
    (earlier.bases == trace.bases && earlier.events == trace.events.take 3)
  let literal ← write input {} .literal
  check "literal-only frames produce the same typed events"
    (wire.len < literal.len && (← observe literal) == { trace with termination := .eos (literal.len - 8) })
  let [.record [_, .dictionary nullable ints, _, .dictionary required names], _, _, _, _] := trace.events
    | throw (IO.userError "typed dictionary slots in first record")
  check "original nullable slots and required live null references remain distinct"
    (nullable.take 3 == [some 0, some 1, none] && ints.cells.take 3 ==
      [some (.int32 (-2147483648)), none, none] &&
      required[0]? == some (some 1) && names.cells[0]? == some none)

  expectFailure "future index" { input with steps := [.record middle, numeric] }
    (.planning (.baseOrRecord (.shape (.index 2 1 0 (.outOfBounds 0 4 4)))))
  expectFailure "wrong typed delta" { input with steps := [.record first, .append 0 (.utf8 [some "wrong"])] }
    (.planning (.deltaType 3 0 .int32 .utf8))
  expectFailure "unknown delta ID" { input with steps := [.append 7 (.int32 [])] }
    (.planning (.unknownId 2 7))

  let tooWide := first.set 1 (.indices (List.replicate 32 (some 256)))
  expectFailure "wire width is checked even when an append makes the index in bounds"
    { input with steps := [.append 0 (.int32 (List.replicate 253 (some 0))), .record tooWide] }
    (.planning (.baseOrRecord (.indexWidth 3 1 0 0 ⟨.i8, false⟩ 256)))

  expectFailure "cumulative append limit" input (.planning (.deltaLimit 5)) { tight with deltas := 1 }
  expectFailure "cumulative dictionary entries" input (.planning (.budget (.encoding .entryLimit)))
    { tight with zstd.typed.stream.entries := 42 }
  expectFailure "cumulative physical bytes" input (.encoding (.limit 6 .physicalBytes 224 223))
    { tight with zstd.physicalBytes := 1223 }
  expectFailure "cumulative expansion bytes" input (.encoding (.limit 6 .expandedBytes 372 371))
    { tight with zstd.body.expandedBytes := 1574 }
  expectFailure "cumulative wire bytes" input (.encoding (.limit 6 .wireBytes 560 559))
    { tight with zstd.typed.stream.wireBytes := wire.len - 1 }
  expectFailure "cumulative work" input (.encoding (.limit 6 .work 933 932))
    { tight with zstd.typed.work := 5762 }
  expectFailure "cumulative compressed bytes" input (.encoding (.buffer 6 (.limit 6 .compressedBytes 26 25)))
    { tight with zstd.body.compressedBytes := 90 }
  expectFailure "cumulative blocks" input (.encoding (.buffer 6 (.limit 6 .blocks 2 1)))
    { tight with zstd.body.blocks := 6 }
  expectFailure "per-buffer window" input (.encoding (.buffer 6 (.limit 1 .window 132 131)))
    { tight with zstd.body.zstdWindow := 131 }

  if let some path := directory then
    IO.FS.createDirAll path
    IO.FS.writeBinFile (path / "typed-zstd-delta-stream-writer.arrows") exact.toByteArray
  IO.println "Arrow IPC typed ZSTD delta stream writer: ordered appends, frame-local slots, null routes and exact limits passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Writer.Tests
