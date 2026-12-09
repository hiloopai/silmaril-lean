module

public import Mathlib.Init

/-! # Three-bit read, write and execute permissions

`RWX` is a semantic three-bit permission value. Its internal mask order is fixed for computation
only: read is `4`, write is `2`, and execute is `1`. The order is not an ABI or a parser format.
The only representation field is a bounded `Fin 8`; callers construct and inspect it explicitly.

`Tag` gives the eight semantic cases, including `none`. The Boolean accessors expose the three
masks and `wxSafe` expresses W^X as the negation of simultaneous write and execute permission.
This module contains no raw codec or operating-system interpretation.
-/

@[expose] public section

namespace Silmaril.Permission

/-- A bounded three-bit read/write/execute mask. -/
structure RWX where
  /-- Internal mask, with read `4`, write `2`, and execute `1`. -/
  bits : Fin 8
  deriving DecidableEq, Repr

/-- The eight semantic permission cases. -/
inductive Tag where
  | none
  | r
  | w
  | x
  | rw
  | rx
  | wx
  | rwx
  deriving DecidableEq, Repr

namespace RWX

/-- Test the read mask (`4`). -/
def read (p : RWX) : Bool := decide ((p.bits.val &&& 4) = 4)

/-- Test the write mask (`2`). -/
def write (p : RWX) : Bool := decide ((p.bits.val &&& 2) = 2)

/-- Test the execute mask (`1`). -/
def execute (p : RWX) : Bool := decide ((p.bits.val &&& 1) = 1)

/-- W^X safety: write and execute may not both be present. -/
def wxSafe (p : RWX) : Bool := !(p.write && p.execute)

/-- Interpret the mask as one of the eight semantic tags. -/
def toTag (p : RWX) : Tag :=
  if p.read = true then
    if p.write = true then
      if p.execute = true then .rwx else .rw
    else if p.execute = true then .rx else .r
  else if p.write = true then
    if p.execute = true then .wx else .w
  else if p.execute = true then .x else .none

end RWX

namespace Tag

/-- The expected read flag for a semantic tag. -/
def read : Tag → Bool
  | .none => false
  | .r => true
  | .w => false
  | .x => false
  | .rw => true
  | .rx => true
  | .wx => false
  | .rwx => true

/-- The expected write flag for a semantic tag. -/
def write : Tag → Bool
  | .none => false
  | .r => false
  | .w => true
  | .x => false
  | .rw => true
  | .rx => false
  | .wx => true
  | .rwx => true

/-- The expected execute flag for a semantic tag. -/
def execute : Tag → Bool
  | .none => false
  | .r => false
  | .w => false
  | .x => true
  | .rw => false
  | .rx => true
  | .wx => true
  | .rwx => true

/-- Construct the mask for a semantic tag. -/
def toRWX : Tag → RWX
  | .none => ⟨⟨0, by decide⟩⟩
  | .r => ⟨⟨4, by decide⟩⟩
  | .w => ⟨⟨2, by decide⟩⟩
  | .x => ⟨⟨1, by decide⟩⟩
  | .rw => ⟨⟨6, by decide⟩⟩
  | .rx => ⟨⟨5, by decide⟩⟩
  | .wx => ⟨⟨3, by decide⟩⟩
  | .rwx => ⟨⟨7, by decide⟩⟩

end Tag

/-- Construct the mask for a semantic tag. -/
def ofTag : Tag → RWX := Tag.toRWX

/-- Interpret a mask as its semantic tag. -/
def toTag : RWX → Tag := RWX.toTag

end Silmaril.Permission
