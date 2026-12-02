module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Tests

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def pack (bytes : ByteArray) : KBytes := BodyCompression.Internal.pack bytes.data.toList

private def wire : KBytes :=
  pack (include_bytes
    "../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-values-zstd.arrows")

private def plain : KBytes :=
  pack (include_bytes
    "../../../../../../../../tests/formats/arrow-ipc/lz4-frame/mixed-values-plain.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  pack <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def observe (source : KBytes) (limits : Limits := {}) : IO Trace :=
  match read limits source with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening typed ZSTD stream: {repr cause}")

private def expectStop (label : String) (source : KBytes) (stop : Termination) (expected : Trace)
    (batches : Nat) (limits : Limits := {}) : IO Unit := do
  let trace ← observe source limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check (label ++ " preserves completed typed frames")
    (trace.fields == expected.fields && trace.bases == expected.bases &&
      trace.batches == expected.batches.take batches)

private def tight : Limits := {
  typed.work := 18073
  typed.stream := {
    wireBytes := 2288
    entries := 160
    totalRows := 128
    ipc := { fields := 4, rows := 128, batches := 2 } }
  physicalBytes := 864
  body := {
    observation := { totalRows := 288, totalCells := 672 }
    expandedBytes := 14816
    compressedBytes := 684
    blocks := 13
    entropyWork := 806177
    historyWork := 0
    bufferBytes := 10273 } }

public def run : IO Unit := do
  let trace ← observe wire tight
  let .ok reference := Values.read {} plain | throw (IO.userError "open PyArrow plain typed reference")
  check "exact ZSTD typed bases, slots and batches match the uncompressed observations through EOS"
    (trace.fields == reference.fields && trace.bases == reference.bases && trace.batches == reference.batches &&
      trace.batches.length == 2 && trace.termination == .eos 2280)
  let some [_, ObservedColumn.dictionary indices strings, _, ObservedColumn.dictionary numeric ints] := trace.batches[0]?
    | throw (IO.userError "typed dictionary columns")
  check "schema IDs and original slots distinguish null indices from live null references"
    (indices.take 4 == [some 0, none, some 1, some 31] &&
      strings.cells[1]? == some none && strings.cells[2]? == some none &&
      numeric.take 4 == [some 0, some 1, some 2, some 127] &&
      ints.cells.take 3 == [some (.int32 (-2147483648)), none, some (.int32 2147483647)])

  -- Replace only the first base's bitmap with a literal sentinel and a
  -- shorter descriptor. Keep the physical body extent and zero the new gap.
  let bitmap := (plain.readLE 560 4).getD 0
  let literal := patch (patch (patch (patch wire 520 8 12) 584 8 (2^64 - 1)) 592 4 bitmap) 596 9 0
  check "literal, empty and compressed descriptors compose" ((← observe literal) == trace)
  let schema := Many.Writer.Internal.schemaFrameWithFeature 2
    (trace.fields.map Values.Writer.Internal.fragment)
  let marked := (schema ++ wire.slice 384 (wire.len - 384)).canon 256
  expectStop "explicit COMPRESSED_BODY" marked (.eos (marked.len - 8)) trace 2
  let wrongFeature := (patch schema 88 8 1 ++ wire.slice 384 (wire.len - 384)).canon 256
  check "replacement feature remains outside the profile" (match read {} wrongFeature with
    | .error (.frame (.schema (.unsupported .schemaFeatures))) => true
    | _ => false)
  check "LZ4 still refuses ZSTD metadata" (match Lz4.read {} wire with
    | .ok result => result.termination == .failed 0 384 (.typed (.stream (.frame (.metadata (.unsupported .compression)))))
    | _ => false)
  check "the ZSTD profile requires its codec table" (match read {} plain with
    | .ok result => result.termination == .failed 0 384 (.typed (.stream (.frame (.metadata (.unsupported .compression)))))
    | _ => false)

  expectStop "one-under cumulative expanded bytes" wire (.failed 3 1760 (.buffer (.expansionLimit 516 515)))
    trace 1 { tight with body.expandedBytes := 14815 }
  expectStop "one-under cumulative physical bytes" wire (.failed 3 1760 (.physicalLimit 208 207))
    trace 1 { tight with physicalBytes := 863 }
  expectStop "one-under cumulative compressed bytes" wire (.failed 3 1760 (.buffer (.compressedBytesLimit 195 194)))
    trace 1 { tight with body.compressedBytes := 683 }
  expectStop "one-under cumulative blocks" wire (.failed 3 1760 (.buffer (.blockLimit 1 0)))
    trace 1 { tight with body.blocks := 12 }
  expectStop "one-under cumulative entropy" wire (.failed 3 1760 (.buffer (.entropyWorkLimit 66224 66223)))
    trace 1 { tight with body.entropyWork := 806176 }
  expectStop "one-under work leaves the completed batch prefix intact"
    wire (.failed 4 2280 (.typed (.stream .workLimit))) trace 2 { tight with typed.work := 18072 }
  expectStop "late invalid signed length word"
    (patch wire 2072 8 (2^63)) (.failed 3 1760 (.buffer (.buffer 1 (.invalidLengthWord (2^63)))))
    trace 1
  expectStop "late invalid Zstd frame signature"
    (patch wire 2080 4 0) (.failed 3 1760 (.buffer (.buffer 1 (.zstd (.frame .badMagic)))))
    trace 1
  IO.println "Arrow IPC typed ZSTD stream: PyArrow bases and slots, exact budgets and localized prefix refusals passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Tests
