module

import Silmaril.Formats.Sqlite.Vacuum.Rebuild
meta import Silmaril.Formats.Sqlite.Vacuum.Rebuild

open Silmaril.Formats.Sqlite

/-- Compare adjacent allocations with File's physical page roles. -/
private def window (h : File.Header) (first : Nat) : IO Unit := do
  for n in [first:first+6] do
    let p := Vacuum.pageAddress h n
    let q := Vacuum.pageAddress h (n+1)
    let reserved := fun x => x == h.lockPage || h.isPointerMapPage x
    unless p < q && !reserved p && !reserved q do
      throw (IO.userError s!"bad address at ordinal {n}, page {p}")
    for gap in [p+1:q] do
      unless reserved gap do throw (IO.userError s!"skipped ordinary page {gap}")

public def main : IO Unit := do
  let some image := File.parse? Vacuum.emptySource | throw (IO.userError "empty image")
  for size in [512,1024,2048,4096,8192,16384,32768,65536] do
    for reserve in [:min 255 (size-480) + 1] do
      let h := { image.header with pageSize := size, reserved := reserve, largestRoot := 1 }
      unless Vacuum.pageAddress h 1 == 1 do throw (IO.userError "moved catalog")
      let slots := h.usableSize / 5
      let near := h.lockPage - h.lockPage / (slots + 1)
      window h 1
      window h (slots - 2)
      window h (near - 3)
      window { h with largestRoot := 0 } (h.lockPage - 3)
  -- Exercise a real four-byte overflow link across the lock without
  -- allocating a gigabyte of unrelated pages.
  let h := { image.header with pageSize := 512 }
  let .ok [a, b] := BTree.Rowid.Write.layoutOverflowChain 512 (h.lockPage-1)
    (List.replicate 509 0xaa) (Vacuum.pageAddress h) | throw (IO.userError "chain")
  unless a.number + 1 == h.lockPage && b.number == h.lockPage + 1 &&
      a.bytes.take 4 == File.Write.be 4 b.number && b.bytes.take 4 == [0,0,0,0] do
    throw (IO.userError "wrong overflow address")
