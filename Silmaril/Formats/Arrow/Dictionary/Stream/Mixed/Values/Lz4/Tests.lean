module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Tests

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def pack (bytes : ByteArray) : KBytes := BodyCompression.Internal.pack bytes.data.toList

private def wire : KBytes :=
  pack (include_bytes
    "../../../../../../../../tests/formats/arrow-ipc/lz4-frame/mixed-values-lz4.arrows")

private def plain : KBytes :=
  pack (include_bytes
    "../../../../../../../../tests/formats/arrow-ipc/lz4-frame/mixed-values-plain.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  pack <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def literalAt (input : KBytes) (descriptorLength start plainStart count : Nat) : KBytes :=
  let previous := (input.readLE descriptorLength 8).getD 0
  let input := patch (patch input descriptorLength 8 (8 + count)) start 8 (2^64 - 1)
  input.slice 0 (start + 8) ++ plain.slice plainStart count ++ KBytes.zeros (previous - 8 - count) ++
    input.slice (start + previous) (input.len - start - previous)

private def observe (source : KBytes) (limits : Limits := {}) : IO Trace :=
  match read limits source with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening typed LZ4 stream: {repr cause}")

private def expectStop (label : String) (source : KBytes) (stop : Termination) (expected : Trace)
    (bases batches : Nat) (limits : Limits := {}) : IO Unit := do
  let trace ← observe source limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check (label ++ " completed prefix")
    (trace.fields == expected.fields && trace.bases == expected.bases.take bases &&
      trace.batches == expected.batches.take batches)

private def withFeature (expected : Trace) (feature : Nat) : KBytes :=
  let schema := Many.Replacement.Writer.Internal.schemaFrameWith
    (expected.fields.map Values.Writer.Internal.fragment)
  patch schema 88 8 feature ++ wire.slice 384 (wire.len - 384)

-- Append a BodyCompression table to the first dictionary metadata and
-- point that RecordBatch at it. Both enum fields are explicitly present.
private def withCompression (codec method : UInt8) : KBytes :=
  let prefixBytes := patch (patch (wire.slice 0 576) 388 4 200) 476 4 108
  let compression := pack ⟨#[8, 0, 8, 0, 4, 0, 5, 0, 8, 0, 0, 0, codec, method, 0, 0]⟩
  prefixBytes ++ compression ++ wire.slice 576 (wire.len - 576)

public def run : IO Unit := do
  let trace ← observe wire
  let .ok reference := Values.read {} plain | throw (IO.userError "open PyArrow uncompressed reference")
  check "exact typed bases and batches across compression" (trace.fields == reference.fields &&
    trace.bases == reference.bases && trace.batches == reference.batches &&
    trace.batches.length == 2 && trace.termination == .eos 2640)
  let some [_, ObservedColumn.dictionary indices strings, _, ObservedColumn.dictionary intIndices ints] := trace.batches[0]?
    | throw (IO.userError "mixed typed record shape")
  check "null index and live null UTF-8 dictionary slot keep separate indices"
    (indices.take 4 == [some 0, none, some 1, some 31] &&
      strings.cells[1]? == some none && strings.cells[2]? == some none)
  check "signed Int32 dictionary uses UInt16 indices and keeps both endpoints"
    (intIndices.take 4 == [some 0, some 1, some 2, some 127] &&
      ints.cells.take 3 == [some (.int32 (-2147483648)), none, some (.int32 2147483647)])

  -- Labeled sentinel edits keep the wire body extents and all other descriptors.
  let mixed := literalAt (literalAt wire 512 576 560 4) 1208 1416 3656 16
  check "literal/empty/compressed descriptors compose in typed dictionary and record bodies"
    ((← observe mixed) == trace)
  let advertised := withFeature trace 2
  let marked ← observe advertised
  check "COMPRESSED_BODY and no-feature producer streams give the same observations"
    (marked.fields == trace.fields && marked.bases == trace.bases && marked.batches == trace.batches &&
      marked.termination == .eos (advertised.len - 8))
  for feature in [1, 7] do
    check s!"unsupported Schema feature {feature}" (match read {} (withFeature trace feature) with
      | .error (.frame (.schema (.unsupported .schemaFeatures))) => true
      | _ => false)
  check "the prior strict reader still refuses compression" (match Values.read {} wire with
    | .ok result => result.termination == .failed 0 384 (.stream (.frame (.metadata (.unsupported .compression))))
    | _ => false)
  check "opt-in compressed profile requires a codec table on each batch" ((← observe plain).termination ==
    .failed 0 384 (.typed (.stream (.frame (.metadata (.unsupported .compression))))))

  let unsupportedCompression := Termination.failed 0 384
    (.typed (.stream (.frame (.metadata (.unsupported .compression)))))
  expectStop "foreign body codec" (withCompression 1 0) unsupportedCompression trace 0 0
  expectStop "foreign body method" (withCompression 0 1) unsupportedCompression trace 0 0
  check "physical, expanded and work allowances admit equality"
    ((← observe wire { physicalBytes := 1256, body.expandedBytes := 14816, typed.work := 18433 }) == trace)

  expectStop "invalid size after one complete record" (patch wire 2328 8 517)
    (.failed 3 2024 (.buffer (.descriptor 1 (.frame (.raw .outputSizeMismatch))))) trace 2 1
  expectStop "bad descriptor after one complete record" (patch wire 2128 8 8)
    (.failed 3 2024 (.typed (.stream (.frame (.body (.malformed .batchLayout)))))) trace 2 1
  expectStop "first bad dictionary frame" (patch wire 584 1 0)
    (.failed 0 384 (.buffer (.descriptor 0 (.frame .magic)))) trace 0 0
  expectStop "physical body cap is cumulative" wire (.failed 3 2024 (.physicalLimit 312 311))
    trace 2 1 { physicalBytes := 1255 }
  expectStop "expanded byte cap is cumulative" wire (.failed 3 2024 (.buffer (.expansionLimit 516 515)))
    trace 2 1 { body.expandedBytes := 14815 }
  expectStop "work includes earlier frames" wire (.failed 3 2024 (.typed (.stream .workLimit)))
    trace 2 1 { typed.work := 17258 }
  expectStop "work includes current expansion before decode" wire
    (.failed 3 2024 (.buffer (.expansionLimit 516 515))) trace 2 1 { typed.work := 18411 }
  expectStop "dictionary ID check precedes decode" (patch wire 880 8 7)
    (.failed 1 816 (.typed (.stream (.unknownId 7)))) trace 1 0
  expectStop "duplicate full base" (wire.slice 0 816 ++ wire.slice 384 (wire.len - 384))
    (.failed 1 816 (.typed (.stream (.duplicateBase 0)))) trace 1 0
  expectStop "all bases precede records" (wire.slice 0 816 ++ wire.slice 1096 (wire.len - 1096))
    (.failed 1 816 (.typed (.stream (.missingBases 1)))) trace 1 0
  expectStop "shared entry cap" wire (.failed 1 816 (.typed (.stream (.frame .entryLimit)))) trace 1 0
    { typed.stream.entries := 159 }
  expectStop "batch cap" wire (.failed 3 2024 (.typed (.stream (.frame .batchLimit)))) trace 2 1
    { typed.stream.ipc.batches := 1 }
  expectStop "exact EOS" (wire ++ KBytes.zeros 1)
    (.failed 4 2640 (.typed (.stream (.frame .trailingBytes)))) trace 2 2
  IO.println "Arrow IPC typed LZ4 stream: PyArrow prefix, both null routes, features and localized refusals passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Tests
