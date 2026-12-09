module

import Silmaril.Prelude.Sector.Page.Thms

/-! Compiled timings for `Sector` and `Blake3Page` (see `README.md`). Each phase runs `count`
operations whose inputs depend on the loop index, and prints `phase,count,total_ns`. -/

open Silmaril

def time (phase : String) (count : Nat) (work : Unit → Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let result := work ()
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{phase},{count},{elapsed}"
  IO.eprintln s!"checksum {phase} {result}"

def loop (count : Nat) (f : Nat → Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [:count] do
    acc := acc + f i
  return acc

public def main (arguments : List String) : IO Unit := do
  let [count] := arguments | throw (IO.userError "expected an iteration count")
  let some count := count.toNat? | throw (IO.userError "invalid count")
  let ramp := Sector.ofNatWrap (KBytes.leVal ((List.range 512).map UInt8.ofNat))
  let page := Blake3Page.ofNatWrap (KBytes.leVal ((List.range 1024).map UInt8.ofNat))
  time "getByte" count fun _ => loop count fun i => (ramp.getByte ⟨i % 512, by omega⟩).toNat
  time "setByte" count fun _ => loop count fun i =>
    (ramp.setByte ⟨i % 512, by omega⟩ (UInt8.ofNat i)).val % 251
  time "toBytesLE" count fun _ => loop count fun i =>
    ((Sector.ofNatWrap (ramp.val + i)).toBytesLE)[i % 512].toNat
  time "toBytesBE" count fun _ => loop count fun i =>
    ((Sector.ofNatWrap (ramp.val + i)).toBytesBE)[i % 512].toNat
  time "roundtrip_LE" count fun _ => loop count fun i =>
    (Sector.ofBytesLE (Sector.ofNatWrap (ramp.val + i)).toBytesLE).val % 251
  time "page_roundtrip" count fun _ => loop count fun i =>
    (Blake3Page.ofBytes (Blake3Page.ofNatWrap (page.toNat + i)).toBytes).toNat % 251
  time "page_getByte" count fun _ => loop count fun i =>
    (page.getByte ⟨i % 1024, by omega⟩).toNat
