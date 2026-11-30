module

import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Defs

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Tests

private def check (label : String) (passed : Bool) : IO Unit := do
  unless passed do throw (IO.userError label)

private def packed (bytes : ByteArray) : KBytes :=
  (KBytes.leaf bytes.size (KBytes.leVal bytes.data.toList)).canon 4096

private def source : KBytes :=
  packed (include_bytes
    "../../../../../../../tests/formats/arrow-ipc/dictionary/mixed-signed-dictionary-indices.arrows")

private def patch (input : KBytes) (offset width value : Nat) : KBytes :=
  packed <| ((KBytes.unpack width value).zipIdx).foldl
    (fun data (byte, i) => data.set! (offset + i) byte) input.toByteArray

private def plainUtf8 (values : List (Option String)) : ObservedColumn :=
  .plain (values.map (Option.map Value.utf8))

private def plainInt32 (values : List (Option Int32)) : ObservedColumn :=
  .plain (values.map (Option.map Value.int32))

/-- Shared typed oracle for the PyArrow stream and file producer cases. -/
public def expected : Trace :=
  ⟨[.plain ⟨"label", true, .utf8⟩, .dictionary ⟨"small", true, 0, false⟩ .i8,
    .plain ⟨"count", false, .int32⟩, .dictionary ⟨"wide", true, 1, false⟩ .i64,
    .dictionary ⟨"middle", true, 2, false⟩ .i16, .dictionary ⟨"regular", false, 3, false⟩ .i32],
   [(0, [some "first"] ++ List.replicate 126 (some "") ++ [some "edge"]),
    (1, [some "東京", none, some "雪"]),
    (2, List.replicate 256 (some "") ++ [some "256", some "257"]),
    (3, [some "normal", some "é"])],
   [[plainUtf8 [some "", none, some "α", some "🍐"],
     .dictionary ⟨[some 127, none, some 0, some 127], [some "edge", none, some "first", some "edge"]⟩,
     plainInt32 [some (-1), some 4, some (-2147483648), some 2147483647],
     .dictionary ⟨[some 2, some 1, none, some 0], [some "雪", none, none, some "東京"]⟩,
     .dictionary ⟨[some 257, some 256, none, some 0], [some "257", some "256", none, some ""]⟩,
     .dictionary ⟨[some 1, some 0, some 0, some 1], [some "é", some "normal", some "normal", some "é"]⟩],
    [.plain [], .dictionary ⟨[], []⟩, .plain [], .dictionary ⟨[], []⟩, .dictionary ⟨[], []⟩, .dictionary ⟨[], []⟩],
    [plainUtf8 [some "été", none], .dictionary ⟨[some 0, some 127], [some "first", some "edge"]⟩,
     plainInt32 [some 7, some (-10)], .dictionary ⟨[some 0, none], [some "東京", none]⟩,
     .dictionary ⟨[some 257, some 256], [some "257", some "256"]⟩,
     .dictionary ⟨[some 0, some 1], [some "normal", some "é"]⟩]],
   .eos 4352⟩

private def observe (input : KBytes) (limits : Limits := {}) : IO Trace :=
  match Signed.read limits input with
  | .ok trace => pure trace
  | .error cause => throw (IO.userError s!"opening mixed signed dictionary stream: {repr cause}")

private def expectStop (label : String) (input : KBytes) (stop : Termination) (complete : Nat)
    (limits : Limits := {}) (bases : Many.Bases := expected.bases) : IO Unit := do
  let trace ← observe input limits
  check s!"{label}: expected {repr stop}, got {repr trace.termination}" (trace.termination == stop)
  check (label ++ " original bases") (trace.bases == bases)
  check (label ++ " original batch prefix") (trace.batches == expected.batches.take complete)

public def run : IO Unit := do
  let exact : Limits := { work := 1265, stream := {
    entries := 391, totalRows := 6, wireBytes := 4360,
    ipc := { fields := 6, batches := 3, rows := 258, bodyBytes := 1048 } } }
  check "PyArrow producer keeps every width, dictionary ID and typed batch"
    ((← observe source exact) == expected)
  let swapped := source.slice 0 544 ++ source.slice 1256 224 ++ source.slice 544 712 ++
    source.slice 1480 (4360 - 1480)
  check "swapping the first two whole bases leaves schema routing intact"
    ((← observe (packed swapped.toByteArray) exact) ==
      { expected with bases := (expected.bases.take 2).reverse ++ expected.bases.drop 2 })
  expectStop "missing full base before records"
    (source.slice 0 2712 ++ source.slice 2920 (4360 - 2920))
    (.failed 3 2712 (.stream (.missingBases 1))) 0 {} (expected.bases.take 3)

  -- Endpoints for every width use the same little-endian decoder.
  for (width, sign) in [(IndexWidth.i8, 128), (.i16, 32768), (.i32, 2^31), (.i64, 2^63)] do
    check "signed positive endpoint"
      ((readIndexCell width KBytes.empty (.leaf width.bytes (sign - 1)) 0).toOption ==
        some (some (Int.ofNat (sign - 1))))
    check "signed negative endpoint"
      ((readIndexCell width KBytes.empty (.leaf width.bytes sign) 0).toOption == some (some (-Int.ofNat sign)))

  -- The last record starts at 3864. The first live Int64 word is at 4320.
  let wide := patch source 4320 8 (2^32)
  expectStop "above-range Int64 index cannot wrap into a valid zero"
    wide (.failed 6 3864 (.index 3 1 (.outOfBounds 0 4294967296 3))) 2
  expectStop "positive Int64 maximum is retained in the refusal"
    (patch source 4320 8 (2^63 - 1)) (.failed 6 3864 (.index 3 1 (.outOfBounds 0 (2^63 - 1) 3))) 2
  expectStop "negative Int64 minimum is retained in the refusal"
    (patch source 4320 8 (2^63)) (.failed 6 3864 (.index 3 1 (.negative 0 (-9223372036854775808)))) 2
  expectStop "earlier Int8 sign failure wins over the later Int64 error"
    (patch wide 4296 1 255) (.failed 6 3864 (.index 1 0 (.negative 0 (-1)))) 2
  check "a null Int64 slot hides its negative physical word"
    ((← observe (patch source 4328 8 (2^63))) == expected)
  expectStop "Int64 payload cannot declare the Int32 extent"
    (patch source 4088 8 8) (.failed 6 3864 (.column 3 (.malformed .bodyValues))) 2
  expectStop "a padded descriptor cannot enlarge the Int8 payload extent"
    (patch source 4024 8 8) (.failed 6 3864 (.column 1 (.malformed .bodyValues))) 2
  expectStop "nonempty validity descriptor has exact bitmap extent"
    (patch source 4072 8 2) (.failed 6 3864 (.column 3 (.malformed .validityBitmap))) 2
  expectStop "width charge precedes decoding"
    wide (.failed 6 3864 (.stream .workLimit)) 2 { exact with work := 1233 }
  expectStop "EOS probe is charged"
    source (.failed 7 4352 (.stream .workLimit)) 3 { exact with work := 1264 }
  check "unsigned dictionary index declaration is refused"
    (match Signed.read {} (patch source 315 1 0) with
     | .error (.frame (.schema (.unsupported .fieldInteger))) => true
     | _ => false)
  check "strict mixed reader retains signed Int32-only indices"
    (match Utf8.read {} source with
     | .error (.frame (.schema (.unsupported .fieldInteger))) => true
     | _ => false)
  IO.println "Arrow IPC V5 mixed signed dictionary widths: checked slots, signed endpoints and first refusals passed"

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Tests
