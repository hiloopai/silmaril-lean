module

import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Tests

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Tests

private def packed (bytes : ByteArray) : KBytes :=
  (KBytes.leaf bytes.size (KBytes.leVal bytes.data.toList)).canon 4096

private def producer : KBytes :=
  packed (include_bytes
    "../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-replacements.arrows")

private def advertised : KBytes :=
  packed (include_bytes
    "../../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-replacements-advertised.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def utf8 (cells : List (Option String)) : TypedColumn :=
  ⟨.utf8, cells.map (Option.map Value.utf8)⟩

private def int32 (cells : List (Option Int32)) : TypedColumn :=
  ⟨.int32, cells.map (Option.map Value.int32)⟩

private def first : Batch :=
  [.plain (utf8 [some "α", some "", none, some "old"]).cells,
   .dictionary [some 2, some 1, none, some 0] (int32 [some 7, none, none, some (-2147483648)]),
   .plain (int32 [some (-1), none, some 0, some 1]).cells,
   .dictionary [some 1, some 2, some 0, some 1] (utf8 [none, some "old", some "é", none])]

public def expected : Trace :=
  ⟨true, Values.Tests.expected.fields,
   [(0, int32 [some (-2147483648), none, some 7]), (1, utf8 [some "é", none, some "old"])],
   [.record [(0, 0), (1, 0)] first,
    .dictionary 0 .replace (int32 [some 2147483647, none]),
    .record [(0, 1), (1, 0)]
      [.plain (utf8 [none, some "β"]).cells, .dictionary [some 0, some 1] (int32 [some 2147483647, none]),
       .plain (int32 [some (-2), some 7]).cells, .dictionary [some 2, some 1] (utf8 [some "old", none])],
    .dictionary 1 .replace (utf8 [some "雪", none]),
    .record [(0, 1), (1, 1)]
      [.plain (utf8 [some "δ", some ""]).cells, .dictionary [some 1, some 0] (int32 [none, some 2147483647]),
       .plain (int32 [some 9, some 0]).cells, .dictionary [some 0, some 1] (utf8 [some "雪", none])],
    .dictionary 0 .append (int32 [some (-7)]),
    .record [(0, 1), (1, 1)]
      [.plain (utf8 [some "next", none]).cells, .dictionary [some 2, some 1] (int32 [some (-7), none]),
       .plain (int32 [some 5, none]).cells, .dictionary [some 1, some 0] (utf8 [none, some "雪"])],
    .dictionary 0 .replace (int32 []),
    .record [(0, 2), (1, 1)]
      [.plain (utf8 [none]).cells, .dictionary [none] (int32 [none]),
       .plain (int32 [some 0]).cells, .dictionary [some 0] (utf8 [some "雪"])] ],
   .eos 3352⟩

private def exact : Limits := {
  updates := 4, decodedEntries := 11, generations := 2
  many := { work := 518, stream := {
    wireBytes := 3360, entries := 6, totalRows := 11
    ipc := { fields := 4, batches := 5, rows := 4, bodyBytes := 88, metadataBytes := 416 } } } }

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def observe (input : KBytes) (limits : Limits) : IO Trace :=
  match read limits input with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening typed replacement stream: {repr cause}")

private def expectStop (label : String) (input : KBytes) (stop : Termination) (events : Nat)
    (limits : Limits := exact) : IO Unit := do
  let trace ← observe input limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check "completed typed batches and their generations are retained"
    (trace.fields == expected.fields && trace.bases == expected.bases && trace.events == expected.events.take events)

public def run : IO Unit := do
  let trace ← observe advertised exact
  check "checked advertised typed replacements, append, empty generation and original nullable indices" (trace == expected)
  let initialFrames := advertised.slice 0 1216 ++ .leaf 8 0xffffffff
  expectStop "the earlier batch is identical with or without the later replacements" initialFrames (.eos 1216) 1
  let final := replay (initial trace.fields trace.bases) trace.events
  check "empty Int32 generation leaves the latest UTF-8 generation intact"
    (final.bases == [(0, int32 []), (1, utf8 [some "雪", none])] && final.generations == [(0, 2), (1, 1)])

  let unadvertised ← observe producer exact
  check "unmodified PyArrow streams retain the earlier record and refuse the unadvertised update"
    (unadvertised == { expected with
      advertised := false
      events := expected.events.take 1
      termination := .failed 3 1176 (.lifecycle (.replacementFeature 0)) })
  expectStop "retired UInt8 index after an Int32 shrink" (patch advertised 1728 1 2)
    (.failed 4 1392 (.mixed (.index 1 0 (.outOfBounds 0 2 2)))) 2
  expectStop "original UTF-8 replacement layout relabeled as Int32" (patch advertised 1816 8 0)
    (.failed 5 1752 (.lifecycle (.values 0 (.stream (.body (.malformed .batchLayout)))))) 3
  expectStop "decode credits are never returned after a replacement" advertised
    (.failed 7 2320 (.lifecycle (.values 0 .decodedEntriesLimit))) 5 { exact with decodedEntries := 10 }
  expectStop "generation cap is per ID and append retains its generation" advertised
    (.failed 9 2864 (.lifecycle (.generationLimit 0))) 7 { exact with generations := 1 }
  expectStop "update cap spans append and full replacement" advertised
    (.failed 9 2864 (.lifecycle .updateLimit)) 7 { exact with updates := 3 }
  expectStop "exact work cap includes EOS inspection" advertised
    (.failed 11 3352 (.lifecycle (.stream .workLimit))) 9 { exact with many.work := 517 }

  check "duplicate full base before all IDs are initialized"
    (match read exact (patch advertised 672 8 0) with
     | .ok result => result.events.isEmpty &&
       result.termination == .failed 1 608 (.lifecycle (.stream (.duplicateBase 0)))
     | .error _ => false)
  check "the wire cap includes all generations"
    (match read { exact with many.stream.wireBytes := 3359 } advertised with
     | .error (.frame .wireLimit) => true
     | _ => false)
  check "compression feature remains unsupported"
    (match read exact (patch advertised 64 8 2) with
     | .error (.frame (.schema (.unsupported .schemaFeatures))) => true
     | _ => false)
  check "strict and append-only readers still reject a replacement advertisement"
    (match Values.read exact.many advertised, Delta.read { many := exact.many } advertised with
     | .error (.frame (.schema (.unsupported .schemaFeatures))),
       .error (.frame (.schema (.unsupported .schemaFeatures))) => true
     | _, _ => false)
  IO.println "Arrow IPC V5 mixed typed replacements: distinct generations, original optional slots and first refusals passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Tests
