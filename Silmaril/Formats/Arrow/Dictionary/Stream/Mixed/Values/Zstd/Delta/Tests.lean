module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Tests

open Values.Delta (Event replay)

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def pack (bytes : ByteArray) : KBytes := BodyCompression.Internal.pack bytes.data.toList

private def wire : KBytes :=
  pack (include_bytes
    "../../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-deltas-zstd.arrows")

private def plain : KBytes :=
  pack (include_bytes
    "../../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-deltas-zstd-reference.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  pack <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def observe (source : KBytes) (limits : Limits := {}) : IO Trace :=
  match Zstd.Delta.read limits source with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening typed ZSTD delta stream: {repr cause}")

private def expectStop (label : String) (source : KBytes) (stop : Termination) (expected : Trace)
    (events : Nat) (limits : Limits := {}) : IO Unit := do
  let trace ← observe source limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check (label ++ " preserves the completed typed prefix")
    (trace.fields == expected.fields && trace.bases == expected.bases &&
      trace.events == expected.events.take events)

private def tight : Limits := {
  deltas := 2
  zstd := {
    typed.work := 14750
    typed.stream := {
      wireBytes := 3816
      entries := 100
      totalRows := 384
      ipc := { fields := 4, rows := 128, batches := 3, bodyBytes := 432 } }
    physicalBytes := 1640
    body := {
      observation := { totalRows := 484, totalCells := 1636 }
      schemaNameBytes := 20
      expandedBytes := 8116
      compressedBytes := 1178
      blocks := 34
      historyWork := 0 } } }

public def run : IO Unit := do
  let trace ← observe wire tight
  let .ok reference := Values.Delta.read {} plain | throw (IO.userError "open the uncompressed typed reference")
  check "exact typed bases and frame-local events through EOS"
    (trace.fields == reference.fields && trace.bases == reference.bases && trace.events == reference.events &&
      trace.events.length == 5 && trace.termination == .eos 3808)
  let [.record [_, .dictionary indices ints, _, .dictionary required strings],
      .append 0 numeric, .record _, .append 1 text, .record _] := trace.events
    | throw (IO.userError "two typed appends between three records")
  check "per-ID appends and original nullable and required slots"
    (numeric.kind == .int32 && numeric.cells.length == 64 && text.kind == .utf8 && text.cells.length == 32 &&
      indices.take 3 == [some 0, some 1, none] && ints.cells.take 3 ==
        [some (.int32 (-2147483648)), none, none] &&
      required[0]? == some (some 1) && strings.cells[0]? == some none)
  let middle := replay trace.bases (trace.events.take 2)
  let final := replay trace.bases trace.events
  check "the numeric update leaves the text base unchanged and the text update preserves numeric cells"
    (middle.lookup 1 == trace.bases.lookup 1 && final.lookup 0 == middle.lookup 0 &&
      (final.lookup 1).any (fun base => base.cells.length == 34))

  expectStop "cumulative physical bytes" wire (.failed 6 3048 (.codec (.physicalLimit 432 431))) trace 4
    { tight with zstd.physicalBytes := 1639 }
  expectStop "cumulative expansion bytes" wire (.failed 6 3048 (.codec (.buffer (.expansionLimit 2292 2291)))) trace 4
    { tight with zstd.body.expandedBytes := 8115 }
  expectStop "cumulative compressed payload bytes" wire
    (.failed 6 3048 (.codec (.buffer (.compressedBytesLimit 319 318)))) trace 4
    { tight with zstd.body.compressedBytes := 1177 }
  expectStop "cumulative ZSTD block headers" wire (.failed 6 3048 (.codec (.buffer (.blockLimit 8 7)))) trace 4
    { tight with zstd.body.blocks := 33 }
  expectStop "cumulative entry capacity" wire (.failed 5 2680 (.lifecycle (.values 1 (.stream .entryLimit)))) trace 3
    { tight with zstd.typed.stream.entries := 99 }
  expectStop "append fuel" wire (.failed 5 2680 (.lifecycle .deltaLimit)) trace 3 { tight with deltas := 1 }
  expectStop "copy and rebind work is checked before expansion" wire
    (.failed 3 1664 (.lifecycle (.values 0 .dictionaryWorkLimit))) trace 1
    { tight with zstd.typed.work := 4780 }
  expectStop "cumulative work reaches EOS only at the exact limit" wire
    (.failed 7 3808 (.lifecycle (.stream .workLimit))) trace 5
    { tight with zstd.typed.work := 14749 }

  -- Synthetic controls edit only the named late update.
  expectStop "a full replacement is refused" (patch wire 2747 1 0)
    (.failed 5 2680 (.lifecycle (.replacement 1))) trace 3
  expectStop "an unknown delta ID is refused" (patch wire 2752 8 99)
    (.failed 5 2680 (.lifecycle (.stream (.unknownId 99)))) trace 3
  expectStop "the UTF-8 delta layout cannot update the Int32 ID" (patch wire 2752 8 0)
    (.failed 5 2680 (.codec (.typed (.stream (.frame (.body (.malformed .batchLayout))))))) trace 3
  expectStop "a malformed delta payload is localized" (patch wire 2904 4 0)
    (.failed 5 2680 (.codec (.buffer (.buffer 0 (.zstd (.frame .badMagic)))))) trace 3
  -- Move the complete numeric delta to the first base position.
  let early := wire.slice 0 384 ++ wire.slice 1664 272 ++ wire.slice 624 (wire.len - 624)
  let earlyTrace ← observe early
  check "delta before an initial full base is refused"
    (earlyTrace.bases.isEmpty && earlyTrace.events.isEmpty &&
      earlyTrace.termination == .failed 0 384 (.codec (.typed (.stream (.frame .delta)))))
  IO.println "Arrow IPC typed ZSTD deltas: genuine appends, frame-local slots, budgets and prefix refusals passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Tests
