module

import Silmaril.Formats.MessagePack.Defs

open Silmaril.Formats.MessagePack

private def assertThat (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def expectTime (label : String) (wire : List UInt8) (seconds : Int) (nanos : Nat) :
    IO Timestamp := do
  match decode wire with
  | .error reason => throw (IO.userError s!"{label}: unexpected {repr reason}")
  | .ok time =>
    assertThat label (time.seconds.toInt == seconds && time.nanoseconds.val == nanos)
    return time

private def expectError (label : String) (wire : List UInt8) (expected : DecodeError) : IO Unit :=
  match decode wire with
  | .ok time => throw (IO.userError s!"{label}: unexpected {repr time}")
  | .error reason => assertThat s!"{label}: got {repr reason}" (decide (reason = expected))

-- Literal vectors derived from the pinned wire diagrams. See the project document.
private def canonicalVectors : List (String × Int × Nat × List UInt8) := [
  ("epoch", 0, 0, [0xd6, 0xff, 0, 0, 0, 0]),
  ("2^32 - 1", 4294967295, 0, [0xd6, 0xff, 0xff, 0xff, 0xff, 0xff]),
  ("2^32", 4294967296, 0, [0xd7, 0xff, 0, 0, 0, 1, 0, 0, 0, 0]),
  ("fraction selects timestamp64", 1, 1, [0xd7, 0xff, 0, 0, 0, 4, 0, 0, 0, 1]),
  ("34-bit split crosses octets", 4328719365, 123456789,
    [0xd7, 0xff, 0x1d, 0x6f, 0x34, 0x55, 2, 3, 4, 5]),
  ("2^34 - 1 and max nanos", 17179869183, 999999999,
    [0xd7, 0xff, 0xee, 0x6b, 0x27, 0xff, 0xff, 0xff, 0xff, 0xff]),
  ("2^34", 17179869184, 0, [0xc7, 12, 0xff, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]),
  ("negative fraction", -1, 500000000,
    [0xc7, 12, 0xff, 0x1d, 0xcd, 0x65, 0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]),
  ("i64 min", -9223372036854775808, 0, [0xc7, 12, 0xff, 0, 0, 0, 0, 0x80, 0, 0, 0, 0, 0, 0, 0]),
  ("i64 max and max nanos", 9223372036854775807, 999999999,
    [0xc7, 12, 0xff, 0x3b, 0x9a, 0xc9, 0xff, 0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff])]

private def checkCanonical : IO Unit := do
  for (label, seconds, nanos, wire) in canonicalVectors do
    let time ← expectTime s!"{label} decode" wire seconds nanos
    assertThat s!"{label} encode" (encode time == wire)
    assertThat s!"{label} checked constructor" (decide (Timestamp.ofParts? seconds nanos = some time))
    for length in [:wire.length] do
      match decode (wire.take length) with
      | .error _ => pure ()
      | .ok _ => throw (IO.userError s!"{label}: accepted prefix of length {length}")
    expectError s!"{label} trailing data" (wire ++ [0]) .payloadLengthMismatch
  assertThat "half a second before the epoch"
    ((Timestamp.epochNanoseconds ⟨-1, 500000000⟩) == -500000000)

private def checkAlternatives : IO Unit := do
  let canonical : List UInt8 := [0xd6, 0xff, 0, 0, 0, 1]
  let fixed64 : List UInt8 := [0xd7, 0xff, 0, 0, 0, 0, 0, 0, 0, 1]
  let wider ← expectTime "wider fixext 8" fixed64 1 0
  assertThat "normalize fixext 8" (encode wider == canonical)
  let payloads : List (UInt8 × List UInt8) := [
    (4, [0, 0, 0, 1]), (8, [0, 0, 0, 0, 0, 0, 0, 1]),
    (12, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]
  for (width, payload) in payloads do
    for header in [[0xc7, width, 0xff], [0xc8, 0, width, 0xff],
        [0xc9, 0, 0, 0, width, 0xff]] do
      let time ← expectTime s!"alternate frame {repr header}" (header ++ payload) 1 0
      assertThat "normalize wider or alternate frame" (encode time == canonical)

private def checkMalformed : IO Unit := do
  expectError "non-extension tag" [0xc0] .invalidHeader
  expectError "wrong fixed extension type" [0xd6, 1, 0, 0, 0, 0] .wrongType
  expectError "wrong variable extension type" [0xc7, 4, 0xfe, 0, 0, 0, 0] .wrongType
  expectError "unsupported fixext 1" [0xd4, 0xff, 0] .unsupportedLength
  expectError "unsupported fixext 2" [0xd5, 0xff, 0, 0] .unsupportedLength
  expectError "unsupported fixext 16" (0xd8 :: 0xff :: List.replicate 16 0) .unsupportedLength
  expectError "unsupported ext 8 length" [0xc7, 3, 0xff, 0, 0, 0] .unsupportedLength
  expectError "nonzero high ext 16 length byte" [0xc8, 1, 4, 0xff, 0, 0, 0, 0] .unsupportedLength
  expectError "nonzero high ext 32 length byte" [0xc9, 0, 1, 0, 4, 0xff, 0, 0, 0, 0] .unsupportedLength
  expectError "ext 32 truncated header" [0xc9, 0, 0, 0, 4] .invalidHeader
  expectError "ext 16 truncated payload" [0xc8, 0, 4, 0xff, 0, 0, 0] .payloadLengthMismatch
  expectError "ext 8 trailing data" [0xc7, 4, 0xff, 0, 0, 0, 0, 0] .payloadLengthMismatch
  expectError "timestamp64 nanos = 10^9"
    [0xd7, 0xff, 0xee, 0x6b, 0x28, 0, 0, 0, 0, 0] .invalidNanoseconds
  expectError "timestamp96 nanos = 10^9"
    [0xc7, 12, 0xff, 0x3b, 0x9a, 0xca, 0, 0, 0, 0, 0, 0, 0, 0, 0] .invalidNanoseconds
  assertThat "seconds below i64 min" (Timestamp.ofParts? (-9223372036854775809) 0).isNone
  assertThat "seconds above i64 max" (Timestamp.ofParts? 9223372036854775808 0).isNone
  assertThat "nanos = 10^9" (Timestamp.ofParts? 0 1000000000).isNone

public def main : IO Unit := do
  checkCanonical
  checkAlternatives
  checkMalformed
  IO.println "MessagePack timestamp regression passed"
