module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Tests

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  .leaf bytes.size (KBytes.leVal bytes.data.toList)

private def source : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-int32.arrows")

private def deltas : KBytes :=
  packed (include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/many-dictionary-deltas.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def expected : Trace :=
  ⟨[.int32 "count" true, .dictionary ⟨"fruit", true, 0, true⟩,
    .int32 "required" false, .dictionary ⟨"port", false, 1, false⟩],
   [(0, [some "été", none, some "🍐"]), (1, [some "雪", some "Paris"])],
   [[.int32 [some (-2147483648), none, some 2147483647, some (-1)],
     .dictionary ⟨[some 2, none, some 1, some 0], [some "🍐", none, none, some "été"]⟩,
     .int32 [some 0, some (-8), some 12, some (-2)],
     .dictionary ⟨[some 1, some 0, some 1, some 0], [some "Paris", some "雪", some "Paris", some "雪"]⟩],
    [.int32 [], .dictionary ⟨[], []⟩, .int32 [], .dictionary ⟨[], []⟩],
    [.int32 [some 7, some (-10)], .dictionary ⟨[some 0, some 2], [some "été", some "🍐"]⟩,
     .int32 [some 9, some 0], .dictionary ⟨[some 1, some 1], [some "Paris", some "Paris"]⟩]],
   .eos 1784⟩

private def observe (input : KBytes) (limits : Limits := {}) : IO Trace :=
  match Mixed.read limits input with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening mixed dictionary stream: {repr cause}")

private def expectStop (label : String) (input : KBytes) (stop : Many.Termination) (complete : Nat)
    (bases : Many.Bases := expected.bases) (limits : Limits := {}) : IO Unit := do
  let trace ← observe input limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check (label ++ " original bases") (trace.bases == bases)
  check (label ++ " original batch prefix") (trace.batches == expected.batches.take complete)

private def expectOpenError (label : String) (input : KBytes) (error : Many.OpenError)
    (limits : Limits := {}) : IO Unit :=
  match Mixed.read limits input with
  | .error cause => check s!"{label}: expected {repr error}, got {repr cause}" (cause == error)
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly opened")

public def run : IO Unit := do
  let schema := source.slice 0 408
  let fruit := source.slice 408 216
  let port := source.slice 624 208
  let record := source.slice 832 368
  let eos := source.slice 1784 8
  let opening := source.slice 0 832
  let exact : Limits := { work := 209, stream := {
    entries := 5, wireBytes := 1792, totalRows := 6, ipc := { fields := 4, batches := 3, rows := 4 } } }
  check "PyArrow producer has exact typed columns and limits" ((← observe source exact) == expected)
  let permuted := schema ++ port ++ fruit ++ source.slice 832 960
  check "mutated base order keeps physical field order and dictionary ID routing"
    ((← observe (packed permuted.toByteArray) exact) == { expected with bases := expected.bases.reverse })
  expectStop "full dictionaries with no records" (opening ++ eos) (.eos 832) 0

  expectStop "missing base before a record" (schema ++ fruit ++ record ++ eos)
    (.failed 1 624 (.missingBases 1)) 0 (expected.bases.take 1)
  expectStop "missing base before EOS" (schema ++ fruit ++ eos)
    (.failed 1 624 (.missingBases 1)) 0 (expected.bases.take 1)
  expectStop "mutated duplicate base" (schema ++ fruit ++ fruit ++ eos)
    (.failed 1 624 (.duplicateBase 0)) 0 (expected.bases.take 1)
  expectStop "mutated unknown base ID" (patch source 688 8 99)
    (.failed 1 624 (.unknownId 99)) 0 (expected.bases.take 1)
  expectStop "full update after the bases is refused" (opening ++ port ++ eos)
    (.failed 2 832 (.duplicateBase 1)) 0
  expectStop "delta frame remains outside the profile" (opening ++ deltas.slice 1264 216 ++ eos)
    (.failed 2 832 (.frame .delta)) 0

  -- All patch offsets below are in the original PyArrow producer bytes.
  expectOpenError "mutated schema repeats a dictionary ID" (patch source 144 8 0) .duplicateId
  expectOpenError "mutated plain column must be signed" (patch source 403 1 0)
    (.frame (.schema (.unsupported .fieldInteger)))
  expectOpenError "mixed field count includes ordinary fields" source (.frame (.schema (.limit .fields)))
    { exact with stream.ipc.fields := 3 }
  expectOpenError "wire cap precedes schema opening" source (.frame .wireLimit) { exact with stream.wireBytes := 1791 }

  expectStop "mutated ordinary bitmap conflicts with its declared null count" (patch source 1120 1 15)
    (.failed 2 832 (.frame (.column (.malformed .validityBitmap)))) 0
  let layoutError := Many.Error.frame (.body (.malformed .batchLayout))
  expectStop "mutated required ordinary column cannot declare a null" (patch source 1096 8 1)
    (.failed 2 832 layoutError) 0
  expectStop "mutated required dictionary column cannot declare a null index" (patch source 1112 8 1)
    (.failed 2 832 layoutError) 0
  expectStop "mutated plain field node must match record row count" (patch source 1720 8 1)
    (.failed 4 1464 layoutError) 2
  expectStop "mutated record has a missing field node" (patch source 1684 4 3)
    (.failed 4 1464 layoutError) 2
  expectStop "mutated record buffer vector must have exactly two descriptors per field" (patch source 1548 4 7)
    (.failed 4 1464 layoutError) 2
  expectStop "mutated dictionary bounds preserve earlier plain and dictionary columns" (patch source 1760 4 3)
    (.failed 4 1464 (.recordColumn 0 (.indexOutOfBounds 0 3 3))) 2
  expectStop "trailing byte after EOS" (source ++ .leaf 1 0)
    (.failed 5 1784 (.frame .trailingBytes)) 3

  expectStop "dictionary entry cap spans both IDs" source (.failed 1 624 (.frame .entryLimit)) 0
    (expected.bases.take 1) { exact with stream.entries := 4 }
  expectStop "empty record still consumes a slot" source (.failed 4 1464 (.frame .batchLimit)) 2
    expected.bases { exact with stream.ipc.batches := 2 }
  expectStop "total rows are shared by every record" source (.failed 4 1464 (.frame .rowLimit)) 2
    expected.bases { exact with stream.totalRows := 5 }
  expectStop "mixed physical body cap" source (.failed 2 832 (.frame (.body (.limit .bodyBytes)))) 0
    expected.bases { exact with stream.ipc.bodyBytes := 79 }
  expectStop "all fields and the EOS probe are charged" source (.failed 5 1784 .workLimit) 3
    expected.bases { exact with work := 208 }

  check "strict many-field dictionary parser refuses ordinary fields"
    (match Many.read {} source with
    | .error (.frame (.schema (.unsupported (.fieldType 2)))) => true
    | _ => false)
  IO.println "Arrow IPC V5 mixed Int32 and dictionary stream: schema routes, nulls, bounds and prefix failures passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Tests
