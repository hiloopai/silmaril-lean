module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Tests

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Tests

private def packed (bytes : ByteArray) : KBytes :=
  (KBytes.leaf bytes.size (KBytes.leVal bytes.data.toList)).canon 4096

private def source : KBytes :=
  packed (include_bytes
    "../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-deltas.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def utf8 (values : List (Option String)) : TypedColumn :=
  ⟨.utf8, values.map (Option.map Value.utf8)⟩

private def int32 (values : List (Option Int32)) : TypedColumn :=
  ⟨.int32, values.map (Option.map Value.int32)⟩

private def first : Batch :=
  [.plain (utf8 [some "α", some "", none]).cells,
   .dictionary [some 0, some 1, none] (int32 [some (-2147483648), none, none]),
   .plain (int32 [some (-1), none, some 1]).cells,
   .dictionary [some 1, some 0, some 1] (utf8 [none, some "é", none])]

private def expected : Trace :=
  ⟨Values.Tests.expected.fields, [(0, int32 [some (-2147483648), none]), (1, utf8 [some "é", none])],
   [.record first,
    .append 0 (int32 [some 2147483647, none, some (-7)]),
    .record [.plain (utf8 [none, some "β"]).cells,
      .dictionary [some 2, some 3] (int32 [some 2147483647, none]),
      .plain (int32 [some (-2), some 7]).cells,
      .dictionary [some 0, some 1] (utf8 [some "é", none])],
    .append 1 (utf8 [some "", some "雪"]),
    .record [.plain (utf8 [some "δ", none, some ""]).cells,
      .dictionary [some 4, none, some 2] (int32 [some (-7), none, some 2147483647]),
      .plain (int32 [some 9, some 0, some (-1)]).cells,
      .dictionary [some 3, some 2, some 1] (utf8 [some "雪", some "", none])]],
   .eos 2304⟩

private def exact : Limits := { deltas := 2, many := { work := 354, stream := {
  wireBytes := 2312, entries := 9, totalRows := 8,
  ipc := { fields := 4, batches := 3, rows := 3, bodyBytes := 80, metadataBytes := 376 } } } }

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def observe (input : KBytes) (limits : Limits := exact) : IO Trace :=
  match read limits input with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening typed delta stream: {repr cause}")

private def expectStop (label : String) (input : KBytes) (stop : Termination) (events : Nat)
    (limits : Limits := exact) (bases : Nat := 2) : IO Unit := do
  let trace ← observe input limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check "retained completed base and event prefix"
    (trace.fields == expected.fields && trace.bases == expected.bases.take bases &&
      trace.events == expected.events.take events)

public def run : IO Unit := do
  check "PyArrow full typed bases, separate per-ID appends and three original typed records"
    ((← observe source) == expected)
  let firstOnly := source.slice 0 1160 ++ .leaf 8 0xffffffff
  expectStop "reading the first batch alone preserves its exact observation" firstOnly (.eos 1160) 1
  check "numeric append does not change the UTF-8 dictionary"
    ((replay expected.bases (expected.events.take 2)).lookup 1 == expected.bases.lookup 1)
  check "full replay preserves tags, order and null base cells"
    (replay expected.bases expected.events ==
      [(0, int32 [some (-2147483648), none, some 2147483647, none, some (-7)]),
       (1, utf8 [some "é", none, some "", some "雪"])])

  let early := source.slice 0 384 ++ source.slice 1160 192 ++ source.slice 384 776 ++ source.slice 1352 960
  expectStop "delta before its full base" early (.failed 0 384 (.stream (.frame .delta))) 0 exact 0
  let wrongLayout := patch source 1828 4 2
  expectStop "UTF-8 delta under its schema ID needs three buffers" wrongLayout
    (.failed 5 1712 (.values 1 (.stream (.body (.malformed .batchLayout))))) 3
  expectStop "a future index is refused at its own record before the UTF-8 append"
    (patch source 1704 2 2) (.failed 4 1352 (.mixed (.index 3 1 (.outOfBounds 0 2 2)))) 2
  expectStop "undeclared update ID" (patch source 1784 8 7) (.failed 5 1712 (.stream (.unknownId 7))) 3
  expectStop "replacement is refused" (patch source 1779 1 0) (.failed 5 1712 (.replacement 1)) 3
  expectStop "shared entry budget covers both kinds of update" source
    (.failed 5 1712 (.values 1 (.stream .entryLimit))) 3 { exact with many.stream.entries := 8 }
  expectStop "copy and binding work is checked before decoding the wrong delta layout" wrongLayout
    (.failed 5 1712 (.values 1 .dictionaryWorkLimit)) 3 { exact with many.work := 290 }
  expectStop "shared delta frame limit" source (.failed 5 1712 .deltaLimit) 3 { exact with deltas := 1 }
  expectStop "exact work cap includes checking EOS" source (.failed 7 2304 (.stream .workLimit)) 5
    { exact with many.work := 353 }
  check "the wire-byte cap covers bases, updates, records and EOS"
    (match read { exact with many.stream.wireBytes := 2311 } source with
     | .error (.frame .wireLimit) => true
     | _ => false)
  check "the strict mixed-value reader still refuses the first delta"
    (match Values.read exact.many source with
     | .ok trace => trace.batches == [first] && trace.termination == .failed 3 1160 (.stream (.frame .delta))
     | .error _ => false)
  IO.println "Arrow IPC V5 mixed dictionary value deltas: typed snapshots, null routes, limits and first refusal passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Tests
