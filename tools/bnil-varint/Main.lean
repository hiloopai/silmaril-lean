module

import Import
import Varint
import Silmaril.Machine.BNIL.Sail
import Silmaril.Machine.BNIL.VeIR

open Lean BnilVarint Silmaril.Machine.BNIL

def nums (values : List UInt64) : Json := .arr (values.toArray.map (fun n => toJson n.toNat))

def eventJson (event : MemEvent) : Json :=
  nums [event.tag, event.op.code, event.addr, event.width.toUInt64, event.value]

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
  let layout := fixtureLayout.toMemoryLayout
  let trials := cases.map fun (word, direct) =>
    (word, direct, invocations fixtureABI fixtureLayout word direct)
  let mut expected := []
  for tier in tiers do
    let program ← IO.ofExcept (importTier tier json)
    let dir := out / tier.name
    IO.FS.createDirAll dir
    let mut rows := #[]
    for ((word, direct, calls), i) in trials.zipIdx do
      let result ← IO.ofExcept ((runVarint program fixtureLayout fixtureABI word direct).mapError
        fun msg => s!"{tier.name}/{word} direct={direct}: {msg}")
      rows := rows.push (toWire word direct result)
      let mlir ← IO.ofExcept (VeIR.emit program layout calls)
      IO.FS.writeFile (dir / s!"{i}.mlir") mlir
    let sail ← IO.ofExcept (Sail.emitChecked program layout (trials.map fun (_, _, calls) => calls))
    IO.FS.writeFile (dir / "model.sail") sail
    expected := (tier.name, Json.arr rows) :: expected
  IO.FS.writeFile (out / "reference.json") ((Json.mkObj expected).compress ++ "\n")
