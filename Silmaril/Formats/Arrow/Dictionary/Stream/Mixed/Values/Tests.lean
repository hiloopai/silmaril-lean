module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Tests

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  (KBytes.leaf bytes.size (KBytes.leVal bytes.data.toList)).canon 4096

private def source : KBytes :=
  packed (include_bytes
    "../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-values.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def utf8 (values : List (Option String)) : TypedColumn :=
  ⟨.utf8, values.map (Option.map Value.utf8)⟩

private def int32 (values : List (Option Int32)) : TypedColumn :=
  ⟨.int32, values.map (Option.map Value.int32)⟩

private def expected : Trace :=
  ⟨[.plain ⟨"label", true, .utf8⟩, .dictionary ⟨"amount", true, 0, false⟩ .int32 ⟨.i8, false⟩,
    .plain ⟨"count", true, .int32⟩, .dictionary ⟨"name", false, 1, false⟩ .utf8 ⟨.i16, true⟩],
   [(0, int32 [some (-2147483648), none, some 2147483647, some (-7)]),
    (1, utf8 [some "é", none, some ""])],
   [[.plain (utf8 [some "α", some "", none, some "雪", some "z"]).cells,
     .dictionary [some 0, some 1, none, some 2, some 3]
       (int32 [some (-2147483648), none, none, some 2147483647, some (-7)]),
     .plain (int32 [some (-1), none, some 0, some 1, some 2]).cells,
     .dictionary [some 1, some 0, some 2, some 0, some 1] (utf8 [none, some "é", some "", some "é", none])],
    [.plain (utf8 [none, some "β"]).cells,
     .dictionary [some 3, some 0] (int32 [some (-7), some (-2147483648)]),
     .plain (int32 [some (-2), some 7]).cells,
     .dictionary [some 2, some 0] (utf8 [some "", some "é"])]],
   .eos 1552⟩

private def observe (input : KBytes) (limits : Limits := {}) : IO Trace :=
  match read limits input with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening mixed dictionary values stream: {repr cause}")

private def expectStop (label : String) (input : KBytes) (stop : Termination) (bases batches : Nat)
    (limits : Limits := {}) : IO Unit := do
  let trace ← observe input limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check "failed trace retains the schema and both completed prefixes"
    (trace.fields == expected.fields && trace.bases == expected.bases.take bases &&
      trace.batches == expected.batches.take batches)

public def run : IO Unit := do
  let exact : Limits := { work := 217, stream := {
    entries := 7, totalRows := 7, wireBytes := 1560,
    ipc := { fields := 4, batches := 2, rows := 5, bodyBytes := 104 } } }
  check "PyArrow mixed values: exact Int32 endpoints, null bases and indices, and typed batches"
    ((← observe source exact) == expected)
  let swapped := source.slice 0 384 ++ source.slice 568 216 ++ source.slice 384 184 ++ source.slice 784 776
  check "base order is independent of field order and dictionary value kind"
    ((← observe swapped exact) == { expected with bases := expected.bases.reverse })

  -- Synthetic controls over the pinned producer frames.
  expectStop "a Utf8 base with two descriptors cannot use the Int32 layout"
    (patch source 676 4 2) (.failed 1 568 (.stream (.frame (.body (.malformed .batchLayout))))) 1 0
  let wrongId := source.slice 0 384 ++ (patch source 632 8 0).slice 568 216 ++ source.slice 568 992
  expectStop "the schema's Int32 ID refuses a complete Utf8 base layout"
    wrongId (.failed 0 384 (.stream (.frame (.body (.malformed .batchLayout))))) 0 0
  expectStop "the later numeric index fails after one complete batch"
    (patch source 1528 1 4) (.failed 3 1192 (.index 1 0 (.outOfBounds 0 4 4))) 2 1 exact
  expectStop "entries are shared across value types"
    source (.failed 1 568 (.stream (.frame .entryLimit))) 1 0 { exact with stream.entries := 6 }
  expectStop "record work is charged before the bad index is read"
    (patch source 1528 1 4) (.failed 3 1192 (.stream .workLimit)) 2 1 { exact with work := 195 }
  check "the earlier integer-index profile still refuses Int32 dictionary values"
    (match Integer.read {} source with
     | .error (.frame (.schema (.unsupported (.fieldType 2)))) => true
     | _ => false)
  IO.println "Arrow IPC V5 mixed dictionary values: both base types and localized refusals passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Tests
