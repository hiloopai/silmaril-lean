module

import Silmaril.Machine.PageStorage.Thms
import Silmaril.Machine.PageStorage.Lanes.Thms
import Silmaril.Prelude.Sector.ChunkPage.Thms

/-! Compiled timings for the three storage page representations (see `README.md`). Each phase
runs `count` operations whose inputs depend on the loop index and prints
`rep,phase,count,total_ns`; a checksum of the results goes to stderr so no phase is dead code. -/

open Silmaril Silmaril.Machine.Page Silmaril.Machine.PageStorage StoragePage

def data : List UInt8 := (List.range 4096).map fun i => UInt8.ofNat (i + i / 1024)

def time (rep phase : String) (count : Nat) (work : Unit → Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let result := work ()
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{rep},{phase},{count},{elapsed}"
  IO.eprintln s!"checksum {rep} {phase} {result}"

def loop (count : Nat) (f : Nat → Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [:count] do
    acc := acc + f i
  return acc

def idx (i : Nat) : Fin 4096 := ⟨(i * 2654435761) % 4096, Nat.mod_lt _ (by decide)⟩

def bench (rep : String) (P : Type) [StoragePage P] (count : Nat) : IO Unit := do
  let page : P := ofListLE data
  time rep "materialize" count fun _ => loop count fun i =>
    (getByte (ofListLE ((UInt8.ofNat i) :: data.tail) : P) 0).toNat
  time rep "getByte" count fun _ => loop count fun i => (getByte page (idx i)).toNat
  time rep "setByte_getByte" count fun _ => loop count fun i =>
    (getByte (setByte page (idx i) (UInt8.ofNat i)) (idx (i + 1))).toNat
  time rep "setByte_chain" 1 fun _ =>
    let p := (List.range count).foldl (fun p i => setByte p (idx i) (UInt8.ofNat i)) page
    (getByte p (idx 0)).toNat
  time rep "chunk" count fun _ => loop count fun i =>
    (chunk (setByte page (idx i) (UInt8.ofNat i)) ⟨i % 4, by omega⟩).toNat % 251
  time rep "toListLE" count fun _ => loop count fun i =>
    ((toListLE (setByte page (idx i) (UInt8.ofNat i))).foldl (fun a b => a + b.toNat) 0)

public def main (arguments : List String) : IO Unit := do
  let [count] := arguments | throw (IO.userError "expected an iteration count")
  let some count := count.toNat? | throw (IO.userError "invalid count")
  bench "chunk" ChunkPage count
  bench "lane" LanePage count
  bench "tree" (Page 12) count
