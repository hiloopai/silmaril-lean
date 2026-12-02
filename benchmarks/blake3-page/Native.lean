module

import Silmaril.Crypto.Blake3.Page.Paged.Thms

/-! Compiled timings for page → CV and paged root hashing (see `README.md`). Each phase runs
`count` operations whose inputs depend on the loop index and prints `phase,count,total_ns`. -/

open Silmaril Silmaril.Crypto.Blake3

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

/-- A cheap stand-in compression that reads the chaining value, every block word, the counter, the
block length and the flags. It isolates the cost of preparing compression inputs. -/
def mock (input : Input) : CV :=
  let b := input.block
  let s := input.counter.toUInt32 + input.blockLen + input.flags
  #v[input.cv[0] ^^^ b[0] ^^^ b[8] + s, input.cv[1] ^^^ b[1] ^^^ b[9], input.cv[2] ^^^ b[2] ^^^ b[10],
    input.cv[3] ^^^ b[3] ^^^ b[11], input.cv[4] ^^^ b[4] ^^^ b[12], input.cv[5] ^^^ b[5] ^^^ b[13],
    input.cv[6] ^^^ b[6] ^^^ b[14], input.cv[7] ^^^ b[7] ^^^ b[15]]

def cvNat (cv : CV) : Nat := cv.toO256.toNat % 1000003

def digestNat (bytes : Bytes) : Nat := KBytes.leVal bytes % 1000003

/-- Page `k` of the official test input (byte `i` of the stream is `i % 251`). -/
def testPage (k : Nat) : Blake3Page :=
  Blake3Page.ofNatWrap (KBytes.leVal ((List.range 1024).map fun i => UInt8.ofNat ((1024 * k + i) % 251)))

def input (n : Nat) : Bytes := (List.range n).map fun i => UInt8.ofNat (i % 251)

public def main (arguments : List String) : IO Unit := do
  let [count, pages] := arguments | throw (IO.userError "expected: COUNT PAGES")
  let some count := count.toNat? | throw (IO.userError "invalid count")
  let some pages := pages.toNat? | throw (IO.userError "invalid page count")
  let page := testPage 0
  -- Input preparation only (mock compression): bytes → blocks vs numbers → blocks.
  time "prep_spec_from_page" count fun _ => loop count fun i =>
    cvNat (chunkOutput mock false ⟨i, page.toListLE⟩)
  time "prep_page" count fun _ => loop count fun i => cvNat (pageOutput mock false i page)
  let bytes := page.toListLE
  time "prep_spec_from_list" count fun _ => loop count fun i => cvNat (chunkOutput mock false ⟨i, bytes⟩)
  -- One page → CV.
  time "cv_spec32_from_list" count fun _ => loop count fun i =>
    cvNat (chunkOutput compress32 false ⟨i, bytes⟩)
  time "cv_numeric32_page" count fun _ => loop count fun i => cvNat (pageOutput compress32 false i page)
  time "cv_swar_from_list" count fun _ => loop count fun i =>
    (Swar.chunkCVSwar ⟨i, bytes⟩).toNat % 1000003
  time "cv_swar_page" count fun _ => loop count fun i => Swar.pageOutputNat false i page % 1000003
  -- End to end: `pages` pages plus a 1-byte tail that depends on the iteration.
  let ps := (List.range pages).map testPage
  let flat := ps.flatMap Blake3Page.toListLE
  let n := max 1 (count / 16)
  time "hash_spec32_from_list" (max 1 (n / 16)) fun _ => loop (max 1 (n / 16)) fun i =>
    digestNat (hashFold compress32 (flat ++ [UInt8.ofNat i]))
  time "hash_swar_from_list" n fun _ => loop n fun i =>
    digestNat (Swar.hashSwar (flat ++ [UInt8.ofNat i]))
  time "hash_paged_swar" n fun _ => loop n fun i =>
    digestNat (PagedInput.ofPagesTail 0 ps [UInt8.ofNat i]).hashSwar
  time "hash_paged_swar_with_toListLE" n fun _ => loop n fun i =>
    digestNat (Swar.hashSwar (ps.flatMap Blake3Page.toListLE ++ [UInt8.ofNat i]))
  time "hash_pagedbytes_ofBytes_swar" n fun _ => loop n fun i =>
    digestNat (PagedBytes.ofBytes (flat ++ [UInt8.ofNat i]) : PagedBytes Blake3Page).blake3HashSwar
  -- Correctness spot check: with tail byte `(1024 * pages) % 251` this is the official test input.
  let x := PagedInput.ofPagesTail 0 ps [UInt8.ofNat ((1024 * pages) % 251)]
  IO.eprintln s!"agree {decide (x.hashSwar = hashFold compress32 (input (1024 * pages + 1)))}"
