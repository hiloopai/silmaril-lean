module

import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Tests

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  (KBytes.leaf bytes.size (KBytes.leVal bytes.data.toList)).canon 4096

private def source : KBytes :=
  packed (include_bytes
    "../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-integer-dictionary-indices.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def plainUtf8 (values : List (Option String)) : Signed.ObservedColumn :=
  .plain (values.map (Option.map Value.utf8))

private def plainInt32 (values : List (Option Int32)) : Signed.ObservedColumn :=
  .plain (values.map (Option.map Value.int32))

/-- Typed observations shared by the producer and writer fixture checks. -/
public def expected : Trace :=
  ⟨[.plain ⟨"label", true, .utf8⟩, .dictionary ⟨"small", true, 0, false⟩ ⟨.i8, false⟩,
    .plain ⟨"count", false, .int32⟩, .dictionary ⟨"wide", true, 1, false⟩ ⟨.i64, false⟩,
    .dictionary ⟨"middle", true, 2, false⟩ ⟨.i16, false⟩, .dictionary ⟨"regular", false, 3, false⟩ ⟨.i32, false⟩,
    .dictionary ⟨"signed", true, 4, false⟩ ⟨.i8, true⟩],
   [(0, [some "first"] ++ List.replicate 127 (some "") ++ [some "high bit"]),
    (1, [some "東京", none, some "雪"]),
    (2, List.replicate 256 (some "") ++ [some "256", some "257"]),
    (3, [some "normal", some "é"]), (4, [some "signed zero", some "signed one"])],
   [[plainUtf8 [some "", none, some "α", some "🍐"],
     .dictionary ⟨[some 128, none, some 0, some 128], [some "high bit", none, some "first", some "high bit"]⟩,
     plainInt32 [some (-1), some 4, some (-2147483648), some 2147483647],
     .dictionary ⟨[some 2, some 1, none, some 0], [some "雪", none, none, some "東京"]⟩,
     .dictionary ⟨[some 257, some 256, none, some 0], [some "257", some "256", none, some ""]⟩,
     .dictionary ⟨[some 1, some 0, some 0, some 1], [some "é", some "normal", some "normal", some "é"]⟩,
     .dictionary ⟨[some 1, none, some 0, some 0], [some "signed one", none, some "signed zero", some "signed zero"]⟩],
    [.plain [], .dictionary ⟨[], []⟩, .plain [], .dictionary ⟨[], []⟩, .dictionary ⟨[], []⟩,
     .dictionary ⟨[], []⟩, .dictionary ⟨[], []⟩],
    [plainUtf8 [some "été", none],
     .dictionary ⟨[some 0, some 128], [some "first", some "high bit"]⟩, plainInt32 [some 7, some (-10)],
     .dictionary ⟨[some 0, none], [some "東京", none]⟩, .dictionary ⟨[some 257, some 256], [some "257", some "256"]⟩,
     .dictionary ⟨[some 0, some 1], [some "normal", some "é"]⟩,
     .dictionary ⟨[none, some 1], [none, some "signed one"]⟩]],
   .eos 4840⟩

private def observe (input : KBytes) (limits : Limits := {}) : IO Trace :=
  match read limits input with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening mixed integer dictionary stream: {repr cause}")

private def expectStop (label : String) (input : KBytes) (stop : Termination) (complete : Nat)
    (limits : Limits := {}) (bases : Many.Bases := expected.bases) : IO Unit := do
  let trace ← observe input limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check "failed trace retains the exact schema and accepted bases"
    (trace.fields == expected.fields && trace.bases == bases)
  check "failed trace retains exactly the completed prefix" (trace.batches == expected.batches.take complete)

public def run : IO Unit := do
  let exact : Limits := { work := 1398, stream := {
    entries := 394, totalRows := 6, wireBytes := 4848,
    ipc := { fields := 7, batches := 3, rows := 258, bodyBytes := 1048 } } }
  check "PyArrow producer recovers every schema index type, including live UInt8 128"
    ((← observe source exact) == expected)
  let swapped := source.slice 0 632 ++ source.slice 1344 224 ++ source.slice 632 712 ++
    source.slice 1568 (4848 - 1568)
  check "base frame order is independent of schema ID routing"
    ((← observe swapped exact) ==
      { expected with bases := (expected.bases.take 2).reverse ++ expected.bases.drop 2 })
  expectStop "missing full base before records" (source.slice 0 3008 ++ source.slice 3232 (4848 - 3232))
    (.failed 4 3008 (.stream (.missingBases 1))) 0 {} (expected.bases.take 4)
  expectStop "entries are shared across signed and unsigned bases" source
    (.failed 4 3008 (.stream (.frame .entryLimit))) 0 { exact with stream.entries := 393 } (expected.bases.take 4)
  let repeatedBase := source.slice 0 3840 ++ source.slice 632 712 ++ source.slice 3840 (4848 - 3840)
  expectStop "a second full base after a record is refused"
    repeatedBase (.failed 6 3840 (.stream (.duplicateBase 0))) 1

  for (width, high) in [(IndexWidth.i8, 128), (.i16, 32768), (.i32, 2^31), (.i64, 2^63)] do
    let value := 2 * high - 1
    check "unsigned maximum retains its full positive value at every width"
      ((Signed.readIndexCellWith false width KBytes.empty (.leaf width.bytes value) 0).toOption ==
        some (some (Int.ofNat value)))

  -- The last record starts at 4288. Its live UInt64 slot begins at 4792.
  let wide := patch source 4792 8 (2^63 + 1)
  expectStop "UInt64 high bit retains the full positive out-of-range value"
    wide (.failed 7 4288 (.index 3 1 (.outOfBounds 0 9223372036854775809 3))) 2 exact
  expectStop "earlier UInt8 bound wins over a later UInt64 bound"
    (patch wide 4768 1 129) (.failed 7 4288 (.index 1 0 (.outOfBounds 0 129 129))) 2 exact
  expectStop "signed Int8 field in the same record still sign-extends"
    (patch source 4833 1 255) (.failed 7 4288 (.index 6 4 (.negative 1 (-1)))) 2 exact
  expectStop "UInt64 data descriptor uses the complete width"
    (patch source 4512 8 8) (.failed 7 4288 (.column 3 (.malformed .bodyValues))) 2 exact
  check "null UInt64 slot hides an out-of-range word"
    ((← observe (patch source 4800 8 (2^64 - 1)) exact) == expected)
  expectStop "width work charge precedes column decode"
    wide (.failed 7 4288 (.stream .workLimit)) 2 { exact with work := 1361 }
  expectStop "EOS must end the stream" (source ++ KBytes.leaf 8 0)
    (.failed 8 4840 (.stream (.frame .trailingBytes))) 3
  check "wire cap includes EOS"
    (match read { exact with stream.wireBytes := 4847 } source with
     | .error (.frame .wireLimit) => true
     | _ => false)
  check "the signed-only reader still refuses unsigned declarations"
    (match Signed.read {} source with
     | .error (.frame (.schema (.unsupported .fieldInteger))) => true
     | _ => false)
  IO.println "Arrow IPC V5 mixed integer dictionary widths: exact high-bit slots and first refusals passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Tests
