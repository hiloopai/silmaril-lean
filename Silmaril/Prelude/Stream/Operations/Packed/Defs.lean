module

public import Silmaril.Prelude.Stream.Operations.Defs
public import Silmaril.Prelude.Bits.Defs

/-! # Packed windows of finite bit and byte trees

These operations clamp the window before using the tree's direct packed reads. The reads use
shifts and power-of-two truncation in a leaf and combine the two partial reads at a crossing. In a byte
result earlier bytes occupy lower numeric positions. Bit results use the same octet layout,
with logical offset zero at the most significant bit of the first octet and an explicit bit
length. Padding in the last octet is zero.
-/

@[expose] public section

namespace Silmaril

open Streams (clippedCount splitLeftLength)

namespace KBits

/-- Read a clipped window as packed bytes with its exact bit length. -/
def readClipped (xs : KBits) (start count : Nat) : Padded :=
  xs.window (min start xs.len) (clippedCount xs.len start count)

/-- Form a clipped bit slice, descending through the relevant branches of the packed tree. -/
def sliceClipped (xs : KBits) (start count : Nat) : KBits :=
  xs.slice (min start xs.len) (clippedCount xs.len start count)

/-- Split in bit units at the boundary determined by the total bit length. -/
def splitUnits (xs : KBits) : KBits × KBits :=
  let k := splitLeftLength xs.len
  (xs.sliceClipped 0 k, xs.sliceClipped k (xs.len - k))

end KBits

namespace KBytes

/-- Read a clipped window into a single little-endian packed leaf. -/
def readClipped (xs : KBytes) (start count : Nat) : KBytes :=
  let n := clippedCount xs.len start count
  .leaf n (xs.read (min start xs.len) n)

/-- Form a clipped byte slice, descending through the relevant branches of the packed tree. -/
def sliceClipped (xs : KBytes) (start count : Nat) : KBytes :=
  xs.slice (min start xs.len) (clippedCount xs.len start count)

/-- Split in byte units at the boundary determined by the total byte length. -/
def splitUnits (xs : KBytes) : KBytes × KBytes :=
  let k := splitLeftLength xs.len
  (xs.sliceClipped 0 k, xs.sliceClipped k (xs.len - k))

end KBytes

end Silmaril
