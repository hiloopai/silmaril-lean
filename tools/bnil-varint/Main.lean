module

import Import
import Silmaril.Machine.BNIL.Sail
import Silmaril.Machine.BNIL.VeIR

open Lean BnilVarint Silmaril.Machine.BNIL

def boundaries (width : Nat) : List UInt64 :=
  let lo : Nat := if width == 1 then 0 else 2^(7 * (width - 1))
  let hi : Nat := 2^(7 * width) - 1
  [lo.toUInt64, ((lo + hi) / 2).toUInt64, hi.toUInt64]

def cases : List (UInt64 × Bool) :=
  let ordinary := (List.range 8).flatMap (fun i => boundaries (i + 1))
  let wide : List UInt64 :=
    [0x0100000000000000, 0x0100000000000001, 0x0102030405060708,
     0x7ffffffffffffffe, 0x7fffffffffffffff, 0x8000000000000000,
     0x8000000000000001, 0xff00000000000000, 0xfffffffffffffffe, 0xffffffffffffffff]
  (ordinary ++ wide).map (·, false) ++
    [(0x4000, true), (0x00ffffffffffffff, true), (0x8000000000000000, true)]

def nums (values : List UInt64) : Json := .arr (values.toArray.map (fun n => toJson n.toNat))

def eventJson (event : MemEvent) : Json :=
  nums [event.phase.code, event.op.code, event.addr, event.width.toUInt64, event.value]

def toWire (word : UInt64) (direct : Bool) (r : VarintRunResult) : Json :=
  let b := r.observation
  Json.mkObj [
    ("input", toJson word.toNat), ("direct", toJson direct), ("trapped", toJson r.trapped),
    ("put", toJson r.putRet.toNat), ("get", toJson r.getRet.toNat), ("decoded", toJson r.decoded.toNat),
    ("len", toJson r.lenRet.toNat), ("writeCount", toJson b.bufWriteCount),
    ("writeMin", toJson b.bufWriteMinOffset), ("writeMax", toJson b.bufWriteMaxOffset),
    ("writeOob", toJson b.bufWriteOobCount), ("coverage", toJson b.exactCoverage),
    ("scratch", toJson b.scratchInBounds), ("encoded", toJson (r.encoded.map UInt8.toNat)),
    ("trace", .arr (r.trace.map eventJson))]

public def main (args : List String) : IO Unit := do
  let [fixture, output] := args | throw (IO.userError "usage: bnil-varint FIXTURE.json OUTPUT_DIR")
  let input ← IO.FS.readFile fixture
  let json ← IO.ofExcept (Json.parse input)
  let out : System.FilePath := output
  IO.FS.createDirAll out
  let mut expected := []
  for tier in tiers do
    let program ← IO.ofExcept (importTier tier json)
    let dir := out / tier.name
    IO.FS.createDirAll dir
    let mut rows := #[]
    for ((word, direct), i) in cases.zipIdx do
      let result ← IO.ofExcept ((runVarint program fixtureLayout fixtureABI word direct).mapError
        fun msg => s!"{tier.name}/{word} direct={direct}: {msg}")
      rows := rows.push (toWire word direct result)
      let mlir ← IO.ofExcept (VeIR.emit program fixtureLayout fixtureABI word direct)
      IO.FS.writeFile (dir / s!"{i}.mlir") mlir
    IO.FS.writeFile (dir / "model.sail") (Sail.emit program fixtureLayout fixtureABI cases)
    expected := (tier.name, Json.arr rows) :: expected
  IO.FS.writeFile (out / "reference.json") ((Json.mkObj expected).compress ++ "\n")
