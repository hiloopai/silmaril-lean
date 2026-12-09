module

import Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer.Defs

namespace Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer.Tests

private def require (label : String) (holds : Bool) : IO Unit :=
  unless holds do throw (IO.userError label)

private def limits : Limits := ⟨4096, 300, 128, 4, 3⟩

private def lowest : Int64 := Int64.ofInt (-(2 ^ 63))
private def highest : Int64 := Int64.ofInt (2 ^ 63 - 1)

private def emitted (values : List Int64) (cap : Limits := limits) : IO Bytes :=
  match encode cap values with
  | .ok wire => pure wire
  | .error reason => throw (IO.userError s!"INT64 delta emission: {repr reason}")

public def run : IO Unit := do
  let empty ← emitted [] { limits with bytes := 5, values := 0, blocks := 0 }
  require "empty count has a complete header" (empty.toList == [0x80, 1, 4, 0, 0])
  let singleton ← emitted [lowest] { limits with blocks := 0 }
  require "singleton signed minimum" (decode .int64 limits 1 singleton == .ok [lowest])
  let uniform ← emitted [-11, -7, -3]
  require "uniform differences use a zero-width miniblock"
    (uniform.toList == [0x80, 1, 4, 3, 21, 8, 0, 0, 0, 0])
  let wide := [0, lowest, -1]
  let wideWire ← emitted wide
  require "signed minimum and maximum differences yield a 64-bit unsigned residual"
    (wideWire.toList[15]? == some 64 && decode .int64 limits 3 wideWire == .ok wide)
  require "positive adjacent overflow" (encode limits [lowest, 0] == .error (.deltaOverflow 1))
  require "negative adjacent overflow" (encode limits [highest, -2] == .error (.deltaOverflow 1))
  require "overflow after the first block reports the original destination ordinal"
    (encode limits (List.replicate 129 lowest ++ [highest]) == .error (.deltaOverflow 129))

  let values := (List.range 270).map fun i => Int64.ofInt ((i % 13 : Nat) * 11 - (i : Int))
  let wire ← emitted values
  let exact : Limits := { limits with bytes := wire.length, values := values.length }
  require "exact measured bounds, full blocks and padded tail" (encode exact values == .ok wire)
  require "every signed tick reads back" (decode .int64 exact values.length wire == .ok values)
  require "one-under bytes" (encode { exact with bytes := wire.length - 1 } values == .error .byteLimit)
  require "one-under values" (encode { exact with values := 269 } values == .error .valueLimit)
  require "one-under blocks" (encode { exact with blocks := 2 } values == .error .blockLimit)
  require "block geometry cap" (encode { exact with blockValues := 127 } values == .error .geometryLimit)
  require "miniblock geometry cap"
    (encode { exact with miniblocksPerBlock := 3 } values == .error .geometryLimit)
  IO.println "Parquet INT64 delta writer: exact bytes and limits, signed boundaries and padded blocks passed"

end Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer.Tests
