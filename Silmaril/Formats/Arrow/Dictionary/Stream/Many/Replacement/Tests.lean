module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Tests

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  .leaf bytes.size (KBytes.leVal bytes.data.toList)

private def source : KBytes :=
  packed (include_bytes "../../../../../../../tests/formats/arrow-ipc/dictionary/many-dictionary-replacements-advertised.arrows")

private def producer : KBytes :=
  packed (include_bytes "../../../../../../../tests/formats/arrow-ipc/dictionary/many-dictionary-replacements.arrows")

private def appends : KBytes :=
  packed (include_bytes "../../../../../../../tests/formats/arrow-ipc/dictionary/many-dictionary-deltas.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, index) => data.set! (offset + index) byte) input.toByteArray

private def required (rows : Nat) : Stream.Batch :=
  ⟨List.replicate rows (some 0), List.replicate rows (some "fixed")⟩

private def expected : Trace :=
  ⟨true, [⟨"fruit", true, 0, true⟩, ⟨"port", true, 1, false⟩, ⟨"required", false, 2, false⟩],
    [(0, [some "old", some "gone", some "retired"]), (1, [some "雪", some "Port"]), (2, [some "fixed"])],
    [.record [0, 0, 0] [⟨[some 2, some 0, none], [some "retired", some "old", none]⟩,
       ⟨[some 0, some 1, none], [some "雪", some "Port", none]⟩, required 3],
     .dictionary 0 .replace [some "new"],
     .record [1, 0, 0] [⟨[some 0, none], [some "new", none]⟩,
       ⟨[some 1, some 0], [some "Port", some "雪"]⟩, required 2],
     .dictionary 1 .append [some "Oslo"],
     .record [1, 0, 0] [⟨[some 0, none, some 0], [some "new", none, some "new"]⟩,
       ⟨[some 2, some 1, none], [some "Oslo", some "Port", none]⟩, required 3],
     .dictionary 0 .append [none, some "🧪"],
     .record [1, 0, 0] [⟨[some 2, some 1, some 0], [some "🧪", none, some "new"]⟩,
       ⟨[some 2, some 0, some 1], [some "Oslo", some "雪", some "Port"]⟩, required 3],
     .dictionary 0 .replace [],
     .record [2, 0, 0] [⟨[none, none], [none, none]⟩,
       ⟨[some 1, some 2], [some "Port", some "Oslo"]⟩, required 2]],
    .eos 3232⟩

private def observe (input : KBytes) (limits : Limits := {}) : IO Trace :=
  match Many.Replacement.read limits input with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening dictionary list replacement stream: {repr cause}")

private def expectStop (label : String) (input : KBytes) (stop : Termination) (complete : Nat)
    (bases : Bases := expected.bases) (limits : Limits := {}) : IO Unit := do
  let trace ← observe input limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check (label ++ " original bases") (trace.bases == bases)
  check (label ++ " ordered prefix") (trace.events == expected.events.take complete)

public def run : IO Unit := do
  -- Offsets are from the feature-advertised mutation of the PyArrow fixture.
  let schema := source.slice 0 384
  let first := source.slice 384 208
  let second := source.slice 592 208
  let third := source.slice 800 200
  let record := source.slice 1000 304
  let replacement := source.slice 1304 192
  let append := source.slice 1768 208
  let eos := source.slice 3232 8
  check "advertised replacements preserve independent typed snapshots" ((← observe source) == expected)
  let unadvertised ← observe producer
  check "PyArrow producer leaves replacement unadvertised"
    (unadvertised == { expected with
      advertised := false, events := expected.events.take 1,
      termination := .failed 4 1264 (.replacementFeature 0) })
  let appended ← observe appends { generations := 0 }
  check "unadvertised append-only stream uses generation zero"
    (!appended.advertised && appended.termination == .eos 2944 &&
      appended.events.all (fun
        | .record generations _ => generations == [0, 0, 0]
        | .dictionary _ update _ => update == .append))
  check "mutated base order preserves snapshots"
    ((← observe (schema ++ third ++ first ++ second ++ source.slice 1000 2240)) ==
      { expected with bases := expected.bases.drop 2 ++ expected.bases.take 2 })
  expectStop "earlier batch is exact through prefix EOS" (source.slice 0 1304 ++ eos) (.eos 1304) 1
  expectStop "complete bases with no events" (source.slice 0 1000 ++ eos) (.eos 1000) 0 expected.bases
    { updates := 0, generations := 0, many.stream.ipc.batches := 0 }

  expectStop "replacement requires all bases" (schema ++ first ++ replacement ++ eos)
    (.failed 1 592 (.stream (.duplicateBase 0))) 0 (expected.bases.take 1)
  expectStop "append requires all bases" (schema ++ first ++ append ++ eos)
    (.failed 1 592 (.stream (.frame .delta))) 0 (expected.bases.take 1)
  expectStop "record requires all bases" (schema ++ first ++ second ++ record ++ eos)
    (.failed 2 800 (.stream (.missingBases 1))) 0 (expected.bases.take 2)
  expectStop "EOS requires all bases" (schema ++ first ++ eos)
    (.failed 1 592 (.stream (.missingBases 2))) 0 (expected.bases.take 1)
  expectStop "mutated unknown update ID" (patch source 1840 8 99)
    (.failed 6 1768 (.stream (.unknownId 99))) 3
  expectStop "mutated retired index after shrink" (patch source 1744 4 2)
    (.failed 5 1496 (.stream (.recordColumn 0 (.indexOutOfBounds 0 2 1)))) 2
  expectStop "mutated record uses a retired index after empty replacement"
    (source.slice 0 2960 ++ source.slice 1496 272 ++ eos)
    (.failed 11 2960 (.stream (.recordColumn 0 (.indexOutOfBounds 0 0 0)))) 8
  expectStop "truncated empty replacement body" (source.slice 0 2952)
    (.failed 10 2784 (.values 0 (.stream (.body (.malformed .truncated))))) 7
  expectStop "trailing byte beyond EOS" (source ++ .leaf 1 0)
    (.failed 12 3232 (.stream (.frame .trailingBytes))) 9

  let exact : Limits := {
    updates := 4, decodedEntries := 10, generations := 2,
    many := { work := 348, stream := {
      entries := 7, totalRows := 13, wireBytes := 3240,
      ipc := { batches := 5, fields := 3 } } } }
  expectStop "cumulative limits at equality" source (.eos 3232) 9 expected.bases exact
  expectStop "base decode budget before the third base body" (source.slice 0 984)
    (.failed 2 800 .baseDecodeLimit) 0 (expected.bases.take 2) { exact with decodedEntries := 5 }
  expectStop "active entry cap spans IDs and credits only retired entries" (source.slice 0 2464)
    (.failed 8 2280 (.values 0 (.stream .entryLimit))) 5 expected.bases { exact with many.stream.entries := 6 }
  expectStop "cumulative decoded count keeps retired entries" (source.slice 0 2464)
    (.failed 8 2280 (.values 0 .decodedEntriesLimit)) 5 expected.bases { exact with decodedEntries := 9 }
  expectStop "work charges old and new entries before the update body" (source.slice 0 2464)
    (.failed 8 2280 (.values 0 .dictionaryWorkLimit)) 5 expected.bases { exact with many.work := 250 }
  let secondIdReplacement := (patch source 1835 1 0).slice 0 1976 ++ eos
  let twoGenerations ← observe secondIdReplacement { exact with generations := 1 }
  check "mutated replacement of a second ID has its own generation allowance"
    (twoGenerations.events == expected.events.take 3 ++ [.dictionary 1 .replace [some "Oslo"]] &&
      twoGenerations.termination == .eos 1976)
  expectStop "one generation permits appends but no second replacement" (source.slice 0 2952)
    (.failed 10 2784 (.generationLimit 0)) 7 expected.bases { exact with generations := 1 }
  expectStop "updates count across IDs including empty replacements" source
    (.failed 10 2784 .updateLimit) 7 expected.bases { exact with updates := 3 }
  expectStop "rows accumulate across generations" source
    (.failed 11 2960 (.stream (.frame .rowLimit))) 8 expected.bases { exact with many.stream.totalRows := 12 }
  expectStop "EOS probe requires remaining work" source
    (.failed 12 3232 (.stream .workLimit)) 9 expected.bases { exact with many.work := 347 }
  check "wire cap is enforced before opening"
    (match Many.Replacement.read { exact with many.stream.wireBytes := 3239 } source with
    | .error (.frame .wireLimit) => true
    | _ => false)
  check "mutated unrelated schema feature is refused"
    (match Many.Replacement.read {} (patch source 64 8 2) with
    | .error _ => true
    | _ => false)
  check "strict and append-only modes refuse the replacement feature"
    (match Many.read {} source, Many.Delta.read {} source with
    | .error first, .error second => first == second
    | _, _ => false)
  IO.println "Arrow IPC dictionary list replacements: feature gate, per-ID snapshots, retired index and bounds passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Tests
