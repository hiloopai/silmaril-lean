module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Two.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Two.Tests

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  .leaf bytes.size (KBytes.leVal bytes.data.toList)

private def source : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/two-dictionaries.arrows")

private def single : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/delta.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, index) => data.set! (offset + index) byte) input.toByteArray

private def observe (input : KBytes) (limits : Limits := {}) : IO Trace :=
  match Two.read limits input with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening two-dictionary stream: {repr cause}")

private def expected : Trace :=
  ⟨(⟨"fruit", true, 0, true⟩, ⟨"place", true, 1, false⟩),
    (some [some "é", none, some "pear"], some [some "雪", some ""]),
    [(⟨[some 2, none, some 1, some 0], [some "pear", none, none, some "é"]⟩,
      ⟨[some 0, some 1, none, some 0], [some "雪", some "", none, some "雪"]⟩),
     (⟨[], []⟩, ⟨[], []⟩),
     (⟨[some 0, some 2], [some "é", some "pear"]⟩, ⟨[some 1, some 0], [some "", some "雪"]⟩)],
    .eos 1280⟩

private def expectStop (label : String) (input : KBytes) (stop : Termination) (complete : Nat)
    (dictionaries : Option DictionaryValues × Option DictionaryValues := expected.dictionaries)
    (limits : Limits := {}) : IO Unit := do
  let actual ← observe input limits
  check s!"{label}: expected {repr stop}, got {repr actual.termination}" (actual.termination == stop)
  check (label ++ " retained dictionaries") (actual.dictionaries == dictionaries)
  check (label ++ " ordered prefix") (actual.batches == expected.batches.take complete)

private def expectOpen (label : String) (input : KBytes) (cause : OpenError)
    (limits : Limits := {}) : IO Unit :=
  check label (match Two.read limits input with
    | .error actual => actual == cause
    | .ok _ => false)

public def run : IO Unit := do
  -- Original frame spans measured from the independent producer bytes.
  let schema := source.slice 0 248
  let first := source.slice 248 208
  let second := source.slice 456 208
  let records := source.slice 664 616
  let eos := source.slice 1280 8
  let rightOnly := (none, expected.dictionaries.2)
  let leftOnly := (expected.dictionaries.1, none)
  check "two-dictionary producer observation" ((← observe source) == expected)
  check "base order is independent of schema order"
    ((← observe (schema ++ second ++ first ++ records ++ eos)) == expected)
  check "rechunked stream spans schema and record bodies"
    ((← observe (source.slice 0 113 ++ source.slice 113 1000 ++ source.slice 1113 175)) == expected)
  let signed ← observe (patch (patch source 120 8 (2^64 - 7)) 520 8 (2^64 - 7))
  check "signed distinct dictionary IDs"
    (signed == { expected with fields := (expected.fields.1, { expected.fields.2 with id := -7 }) })

  expectStop "missing both bases at record" (schema ++ records ++ eos)
    (.failed 0 248 (.missingBase none)) 0 (none, none)
  expectStop "missing second schema ID at record" (schema ++ first ++ records ++ eos)
    (.failed 1 456 (.missingBase (some 1))) 0 leftOnly
  expectStop "missing first schema ID at EOS" (schema ++ second ++ eos)
    (.failed 1 456 (.missingBase (some 0))) 0 rightOnly
  expectStop "missing both bases at EOS" (schema ++ eos)
    (.failed 0 248 (.missingBase none)) 0 (none, none)
  expectStop "both bases and zero records" (schema ++ second ++ first ++ eos) (.eos 664) 0
  expectStop "duplicate base before the other ID" (schema ++ first ++ first ++ records ++ eos)
    (.failed 1 456 (.duplicateBase 0)) 0 leftOnly
  expectStop "late duplicate base retains all records" (schema ++ first ++ second ++ records ++ second ++ eos)
    (.failed 5 1280 (.duplicateBase 1)) 3
  expectStop "unexpected ID at second base" (patch source 520 8 9)
    (.failed 1 456 (.wrongId 9)) 0 leftOnly
  expectStop "unexpected ID at first base" (schema ++ patch second 64 8 9 ++ first ++ records ++ eos)
    (.failed 0 248 (.wrongId 9)) 0 (none, none)
  let delta := single.slice 512 (single.len - 520)
  expectStop "delta before other base" (schema ++ second ++ delta ++ eos)
    (.failed 1 456 (.frame .delta)) 0 rightOnly
  expectStop "delta after both bases" (schema ++ first ++ second ++ records ++ delta ++ eos)
    (.failed 5 1280 (.frame .delta)) 3

  expectStop "right index cannot use the larger left dictionary" (patch source 888 4 2)
    (.failed 2 664 (.recordColumn 1 (.indexOutOfBounds 0 2 2))) 0
  expectStop "negative late right index retains prior batches" (patch source 1272 4 0xffffffff)
    (.failed 4 1072 (.recordColumn 1 (.negativeIndex 0 (-1)))) 2
  check "a null index ignores its physical word" ((← observe (patch source 896 4 0xffffffff)) == expected)
  expectStop "required right field refuses a null index" (patch source 70 1 0)
    (.failed 2 664 (.frame (.body (.malformed .batchLayout)))) 0
  expectStop "second base body cutoff" (source.slice 0 656)
    (.failed 1 456 (.frame (.body (.malformed .truncated)))) 0 leftOnly
  expectStop "late record body cutoff" (source.slice 0 1272)
    (.failed 4 1072 (.frame (.body (.malformed .truncated)))) 2
  expectStop "EOS cutoff" (source.slice 0 1284)
    (.failed 5 1280 (.frame (.envelope (.malformed .truncated)))) 3
  expectStop "EOS trailing byte" (source ++ .leaf 1 0)
    (.failed 5 1280 (.frame .trailingBytes)) 3

  expectStop "cumulative dictionary entries" source
    (.failed 1 456 (.frame .entryLimit)) 0 leftOnly { entries := 4 }
  expectStop "entry limit precedes body decoding" (source.slice 0 656)
    (.failed 1 456 (.frame .entryLimit)) 0 leftOnly { entries := 4 }
  expectStop "cumulative rows span both nonempty batches" source
    (.failed 4 1072 (.frame .rowLimit)) 2 expected.dictionaries { totalRows := 5 }
  expectStop "empty batch consumes a batch slot" source
    (.failed 4 1072 (.frame .batchLimit)) 2 expected.dictionaries { ipc := { batches := 2 } }
  expectStop "limits admit exact totals" source (.eos 1280) 3 expected.dictionaries
    { ipc := { fields := 2, batches := 3 }, entries := 5, totalRows := 6, wireBytes := 1288 }
  expectOpen "wire cap precedes schema parsing" source (.frame .wireLimit) { wireBytes := 1287 }
  expectOpen "source must be bounded" (.node source.len source KBytes.empty)
    (.frame .sourceRepresentation)
  expectOpen "field cap" source (.frame (.schema (.limit .fields))) { ipc := { fields := 1 } }
  expectOpen "IDs must be distinct" (patch source 120 8 0) (.duplicateId 0)
  expectOpen "second index width must be Int32" (patch source 136 4 16)
    (.frame (.schema (.unsupported .fieldInteger)))
  expectOpen "two-field reader refuses one field" single (.frame (.schema (.unsupported .dictionary)))

  check "single-base reader refuses two fields" (!(Stream.read {} source).isOk)
  check "single-ID delta reader refuses two fields" (!(Stream.Delta.read {} source).isOk)
  check "single-ID replacement reader refuses two fields" (!(Stream.Replacement.read {} source).isOk)
  IO.println "Arrow IPC two-dictionary stream: producer, base order, localized failures, limits and single-ID controls passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Two.Tests
