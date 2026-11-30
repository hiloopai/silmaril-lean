module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Two.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Tests

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  .leaf bytes.size (KBytes.leVal bytes.data.toList)

private def source : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/many-dictionaries.arrows")

private def permuted : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/many-dictionaries-permuted.arrows")

private def one : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/base.arrows")

private def two : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/two-dictionaries.arrows")

private def singleDelta : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/delta.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, index) => data.set! (offset + index) byte) input.toByteArray

private def expected : Trace :=
  ⟨[⟨"fruit", true, 0, true⟩, ⟨"place", true, 1, false⟩,
     ⟨"required", false, 2, false⟩, ⟨"empty", true, 3, false⟩],
    [(0, [some "é", none, some "", some "🍐"]), (1, [some "雪", some "Paris"]),
     (2, [some "fixed"]), (3, [])],
    [[⟨[some 3, none, some 1, some 0], [some "🍐", none, none, some "é"]⟩,
      ⟨[some 1, some 0, none, some 0], [some "Paris", some "雪", none, some "雪"]⟩,
      ⟨List.replicate 4 (some 0), List.replicate 4 (some "fixed")⟩,
      ⟨List.replicate 4 none, List.replicate 4 none⟩],
     List.replicate 4 ⟨[], []⟩,
     [⟨[some 0, some 2], [some "é", some ""]⟩,
      ⟨[none, some 1], [none, some "Paris"]⟩,
      ⟨[some 0, some 0], [some "fixed", some "fixed"]⟩,
      ⟨[none, none], [none, none]⟩]],
    .eos 2216⟩

private def observe (input : KBytes) (limits : Limits := {}) : IO Trace :=
  match Many.read limits input with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening dictionary list stream: {repr cause}")

private def expectStop (label : String) (input : KBytes) (stop : Termination) (completed : Nat)
    (ids : List Int := [0, 1, 2, 3]) (limits : Limits := {}) : IO Unit := do
  let trace ← observe input limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check (label ++ " accepted bases") (trace.bases.map Prod.fst == ids)
  check (label ++ " ordered prefix") (trace.batches == expected.batches.take completed)

private def expectOpen (label : String) (input : KBytes) (cause : OpenError)
    (limits : Limits := {}) : IO Unit :=
  check label (match Many.read limits input with
    | .error actual => actual == cause
    | .ok _ => false)

public def run : IO Unit := do
  -- All frame slices are measured from the pinned PyArrow bytes.
  let schema := source.slice 0 432
  let baseFrames := #[source.slice 432 216, source.slice 648 208, source.slice 856 200,
    source.slice 1056 184]
  let records := source.slice 1240 976
  let eos := source.slice 2216 8
  let order := [2, 0, 3, 1]
  check "producer observation" ((← observe source) == expected)
  check "pinned permuted observation"
    ((← observe permuted) == { expected with bases := List.filterMap (expected.bases[·]?) order })
  for i in [:4] do
    for j in [:4] do
      for k in [:4] do
        for l in [:4] do
          let order := [i, j, k, l]
          if order.Nodup then
            let body := (order.filterMap (baseFrames[·]?)).foldr (· ++ ·) (records ++ eos)
            let trace ← observe (schema ++ body)
            check s!"all four-base permutations ({order})"
              (trace == { expected with bases := order.filterMap (expected.bases[·]?) })
  let signed ← observe (patch (patch source 304 8 (2^64 - 7)) 712 8 (2^64 - 7))
  check "signed IDs route by schema"
    (signed.fields.map (·.id) == [0, -7, 2, 3] && signed.bases.lookup (-7) == expected.bases.lookup 1 &&
      signed.batches == expected.batches)
  let single ← observe one
  check "general profile accepts one declared dictionary"
    (single.bases.map Prod.fst == [0] && single.batches.length == 3 && single.termination == .eos 848)
  let pair ← observe two
  check "general profile accepts two declared dictionaries"
    (pair.bases.map Prod.fst == [0, 1] && pair.batches.length == 3 && pair.termination == .eos 1280)

  let first := baseFrames[0]!
  let second := baseFrames[1]!
  let third := baseFrames[2]!
  let fourth := baseFrames[3]!
  expectStop "duplicate base" (schema ++ first ++ first ++ third ++ fourth ++ records ++ eos)
    (.failed 1 648 (.duplicateBase 0)) 0 [0]
  expectStop "unknown base" (patch source 712 8 99) (.failed 1 648 (.unknownId 99)) 0 [0]
  expectStop "missing base before record" (schema ++ first ++ third ++ fourth ++ records ++ eos)
    (.failed 3 1032 (.missingBases 1)) 0 [0, 2, 3]
  expectStop "missing bases at EOS" (schema ++ first ++ eos) (.failed 1 648 (.missingBases 3)) 0 [0]
  expectStop "both populated and empty bases with no records" (source.slice 0 1240 ++ eos)
    (.eos 1240) 0 [0, 1, 2, 3] { stream.ipc.batches := 0 }
  let delta := singleDelta.slice 512 (singleDelta.len - 520)
  expectStop "delta refused during bases" (schema ++ third ++ delta ++ eos)
    (.failed 1 632 (.frame .delta)) 0 [2]
  expectStop "late replacement preserves ordered records" (source.slice 0 2216 ++ second ++ eos)
    (.failed 7 2216 (.duplicateBase 1)) 3
  expectStop "late unknown ID preserves ordered records" (source.slice 0 2216 ++ patch second 64 8 99 ++ eos)
    (.failed 7 2216 (.unknownId 99)) 3

  expectStop "right index cannot use larger left base" (patch source 1560 4 2)
    (.failed 4 1240 (.recordColumn 1 (.indexOutOfBounds 0 2 2))) 0
  expectStop "negative late index retains complete batches" (patch source 2188 4 0xffffffff)
    (.failed 6 1880 (.recordColumn 1 (.negativeIndex 1 (-1)))) 2
  check "a null index hides its physical word" ((← observe (patch source 1600 4 0xffffffff)) == expected)
  expectStop "record node count must match schema" (patch source 1460 4 3)
    (.failed 4 1240 (.frame (.body (.malformed .batchLayout)))) 0
  expectStop "record buffer count must match schema" (patch source 1324 4 7)
    (.failed 4 1240 (.frame (.body (.malformed .batchLayout)))) 0
  expectStop "required column rejects declared nulls" (patch source 1504 8 1)
    (.failed 4 1240 (.frame (.body (.malformed .batchLayout)))) 0
  expectStop "late body cutoff" (source.slice 0 2208)
    (.failed 6 1880 (.frame (.body (.malformed .truncated)))) 2
  expectStop "exact EOS refuses trailing bytes" (source ++ .leaf 1 0)
    (.failed 7 2216 (.frame .trailingBytes)) 3

  let exact : Limits := { work := 263, stream := {
    entries := 7, totalRows := 6, wireBytes := 2224, ipc := { fields := 4, batches := 3 } } }
  expectStop "all cumulative limits at equality" source (.eos 2216) 3 [0, 1, 2, 3] exact
  expectStop "cumulative entry cap" source (.failed 2 856 (.frame .entryLimit)) 0 [0, 1]
    { exact with stream.entries := 6 }
  expectStop "cumulative row cap" source (.failed 6 1880 (.frame .rowLimit)) 2 [0, 1, 2, 3]
    { exact with stream.totalRows := 5 }
  expectStop "batch cap counts empty records" source (.failed 6 1880 (.frame .batchLimit)) 2 [0, 1, 2, 3]
    { exact with stream.ipc.batches := 2 }
  expectStop "work bounds frame scan" source (.failed 0 432 .workLimit) 0 [] { exact with work := 45 }
  expectStop "work bounds base decode before body cutoff" (source.slice 0 610)
    (.failed 0 432 .workLimit) 0 [] { exact with work := 49 }
  expectStop "work bounds ordered base lookup and array binding"
    source (.failed 4 1240 .workLimit) 0 [0, 1, 2, 3] { exact with work := 154 }
  expectStop "work bounds record cells before body decode" source
    (.failed 4 1240 .workLimit) 0 [0, 1, 2, 3] { exact with work := 191 }
  expectStop "empty record spends frame and column work" source
    (.failed 5 1616 .workLimit) 1 [0, 1, 2, 3] { exact with work := 212 }
  expectStop "EOS spends frame work" source (.failed 7 2216 .workLimit) 3 [0, 1, 2, 3]
    { exact with work := 262 }

  expectOpen "schema work cap" source .workLimit { exact with work := 20 }
  expectOpen "schema field cap" source (.frame (.schema (.limit .fields)))
    { exact with stream.ipc.fields := 3 }
  expectOpen "empty schema" (patch source 52 4 0) (.frame (.schema (.unsupported .dictionary)))
  expectOpen "duplicate schema ID" (patch source 304 8 0) .duplicateId
  expectOpen "other signed widths stay excluded" (patch source 320 4 16)
    (.frame (.schema (.unsupported .fieldInteger)))
  expectOpen "wire-byte cap" source (.frame .wireLimit) { exact with stream.wireBytes := 2223 }
  check "single and two-ID readers retain their width restrictions"
    (!(Stream.read {} source).isOk && !(Stream.Two.read {} source).isOk)
  IO.println "Arrow IPC dictionary list stream: all base orders, exact columns, bounded work and refusals passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Tests
