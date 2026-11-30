module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Tests

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  .leaf bytes.size (KBytes.leVal bytes.data.toList)

private def source : KBytes :=
  packed (include_bytes "../../../../../../../tests/formats/arrow-ipc/dictionary/many-dictionary-deltas.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, index) => data.set! (offset + index) byte) input.toByteArray

private def required (rows : Nat) : Stream.Batch :=
  ⟨List.replicate rows (some 0), List.replicate rows (some "fixed")⟩

private def earlier : Event :=
  .record [⟨[some 1, none, some 0], [some "", none, some "été"]⟩,
    ⟨[some 0, some 1, none], [some "雪", none, none]⟩, required 3]

private def firstAppend : Event := .append 0 [none, some "🍐"]

private def expected : Trace :=
  ⟨[⟨"fruit", true, 0, true⟩, ⟨"port", true, 1, false⟩, ⟨"required", false, 2, false⟩],
    [(0, [some "été", some ""]), (1, [some "雪", none]), (2, [some "fixed"])],
    [earlier, firstAppend,
     .record [⟨[some 3, some 2, some 0, none], [some "🍐", none, some "été", none]⟩,
       ⟨[some 1, some 0, none, some 0], [none, some "雪", none, some "雪"]⟩, required 4],
     .append 1 [some "Oslo"],
     .record [⟨[some 0, some 3], [some "été", some "🍐"]⟩,
       ⟨[some 2, some 1], [some "Oslo", none]⟩, required 2],
     .record [⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩],
     .append 0 [some "later"],
     .record [⟨[some 4, none], [some "later", none]⟩,
       ⟨[some 2, some 0], [some "Oslo", some "雪"]⟩, required 2]],
    .eos 2944⟩

private def observe (input : KBytes) (limits : Limits := {}) : IO Trace :=
  match Many.Delta.read limits input with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening dictionary list delta stream: {repr cause}")

private def expectStop (label : String) (input : KBytes) (stop : Termination) (complete : Nat)
    (bases : Bases := expected.bases) (limits : Limits := {}) : IO Unit := do
  let trace ← observe input limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check (label ++ " original bases") (trace.bases == bases)
  check (label ++ " ordered prefix") (trace.events == expected.events.take complete)

public def run : IO Unit := do
  -- Offsets refer to the independent PyArrow producer fixture.
  let schema := source.slice 0 344
  let first := source.slice 344 200
  let second := source.slice 544 216
  let third := source.slice 760 200
  let opening := source.slice 0 960
  let record := source.slice 960 304
  let append := source.slice 1264 216
  let eos := source.slice 2944 8
  check "producer base and typed event order" ((← observe source) == expected)
  check "mutated base frame order preserves snapshots"
    ((← observe (schema ++ third ++ first ++ second ++ source.slice 960 1992)) ==
      { expected with bases := expected.bases.drop 2 ++ expected.bases.take 2 })
  check "first append immediately after all bases is allowed"
    ((← observe (opening ++ append ++ record ++ source.slice 1480 1472)) ==
      { expected with events := firstAppend :: earlier :: expected.events.drop 2 })
  expectStop "earlier batch is exact through a prefix EOS" (source.slice 0 1264 ++ eos)
    (.eos 1264) 1
  expectStop "complete bases with zero records" (opening ++ eos) (.eos 960) 0 expected.bases
    { many.stream.ipc.batches := 0, deltas := 0 }

  expectStop "mutated early delta requires all bases" (schema ++ first ++ append ++ eos)
    (.failed 1 544 (.stream (.frame .delta))) 0 (expected.bases.take 1)
  expectStop "mutated missing third base at record" (schema ++ first ++ second ++ record ++ eos)
    (.failed 2 760 (.stream (.missingBases 1))) 0 (expected.bases.take 2)
  expectStop "mutated duplicate first base" (schema ++ first ++ first ++ second ++ eos)
    (.failed 1 544 (.stream (.duplicateBase 0))) 0 (expected.bases.take 1)
  expectStop "mutated replacement at second append" (patch source 1851 1 0)
    (.failed 6 1784 (.replacement 1)) 3
  expectStop "mutated unknown delta ID" (patch source 1856 8 99)
    (.failed 6 1784 (.stream (.unknownId 99))) 3
  expectStop "mutated future port index cannot use the fruit update" (patch source 1752 4 2)
    (.failed 5 1480 (.stream (.recordColumn 1 (.indexOutOfBounds 0 2 2)))) 2
  expectStop "mutated record descriptor count" (patch source 2076 4 5)
    (.failed 7 1992 (.stream (.frame (.body (.malformed .batchLayout))))) 4
  expectStop "truncated late delta" (source.slice 0 2664)
    (.failed 9 2472 (.values 0 (.stream (.body (.malformed .truncated))))) 6
  expectStop "trailing byte beyond EOS" (source ++ .leaf 1 0)
    (.failed 11 2944 (.stream (.frame .trailingBytes))) 8

  let exact : Limits := { deltas := 3, many := { work := 290, stream := {
    entries := 9, totalRows := 11, wireBytes := 2952, ipc := { batches := 5, fields := 3 } } } }
  expectStop "all cumulative limits at equality" source (.eos 2944) 8 expected.bases exact
  expectStop "shared entries across IDs before append decode" (source.slice 0 1977)
    (.failed 6 1784 (.values 1 (.stream .entryLimit))) 3 expected.bases { exact with many.stream.entries := 7 }
  expectStop "shared work bills the active dictionary before append decode" (source.slice 0 1977)
    (.failed 6 1784 (.values 1 .dictionaryWorkLimit)) 3 expected.bases { exact with many.work := 189 }
  expectStop "delta count spans both IDs" source (.failed 9 2472 .deltaLimit) 6 expected.bases
    { exact with deltas := 2 }
  expectStop "empty record consumes a batch slot" source
    (.failed 10 2672 (.stream (.frame .batchLimit))) 7 expected.bases { exact with many.stream.ipc.batches := 4 }
  expectStop "rows accumulate with every record" source
    (.failed 10 2672 (.stream (.frame .rowLimit))) 7 expected.bases { exact with many.stream.totalRows := 10 }
  expectStop "EOS probe consumes work" source (.failed 11 2944 (.stream .workLimit)) 8 expected.bases
    { exact with many.work := 289 }
  check "wire-byte cap precedes schema parsing"
    (match Many.Delta.read { exact with many.stream.wireBytes := 2951 } source with
    | .error (.frame .wireLimit) => true
    | _ => false)
  let .ok strict := Many.read {} source | throw (IO.userError "strict reader refused schema")
  check "strict list reader retains the prefix before the first delta"
    (strict.bases == expected.bases && strict.batches.length == 1 &&
      strict.termination == .failed 4 1264 (.frame .delta))
  IO.println "Arrow IPC dictionary list deltas: independent updates, frame snapshots, bounds and strict controls passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Tests
