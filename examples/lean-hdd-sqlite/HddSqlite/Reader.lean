module

public import Silmaril.Machine.HDD.Defs

@[expose] public section

namespace HddSqlite

open Silmaril.Machine.HDD

/-- Read an exact logical slice and interpret it as an unsigned little-endian number. -/
def slice {pageLog : Nat} (file : File pageLog) (offset width : Nat) : Option Nat :=
  if offset + width ≤ file.byteLength then
    some ((file.readRange offset width).read 0 width)
  else none

/-- The decoder's reference byte observation with the same logical EOF as the disk file. -/
def byteAt {pageLog : Nat} (file : File pageLog) (offset : Nat) : Option (BitVec 8) :=
  if offset < file.byteLength then some (file.readByte offset).toBitVec else none

/-- Read a range in one independently importable leaf, using absolute file offsets. -/
def leafSlice {pageLog height : Nat} (tree : Tree pageLog height) (base offset width : Nat) :
    Option Nat :=
  if base ≤ offset ∧ offset + width ≤ base + capacity pageLog height then
    some ((tree.readRange (offset - base) width).read 0 width)
  else none

end HddSqlite
