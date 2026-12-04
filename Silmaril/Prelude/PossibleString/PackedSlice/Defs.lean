module

public import Silmaril.Prelude.Span.Defs
public import Silmaril.Prelude.PossibleString.Packing.Defs

/-! # Packed reads of a contiguous slice of a byte point

`PackedSlice.read p s` is the set of packed values that the byte point `p` allows on the
span `s`. It is the existing little-endian window packing `packPointWindowLE`: byte `i` of a
value (`PackedNat.getByte i`, the low lane first) is a byte allowed at address `s.start + i`.
`PackedSlice.Agrees p s v` is membership in that set.

* **Coherence is a product.** Each byte is chosen independently from its own cell, so a slice
  read carries no correlation between addresses. A correlated whole-slice observation is a
  different object, not a `PackedSlice.read`.
* **A hole leaves no read.** An empty cell anywhere in a positive-length span makes the read
  empty, and a zero-length span always reads the zero-width value. This describes success and
  absence only. It is not a poison policy, and holes are not an undefined value.
* **A packed read does not replace indexed reads.** A span with a hole next to a defined byte
  has an empty packed read, while the indexed and zero-filled reads of `PossibleMemory` still
  observe the defined byte.

`sub` and `join` cut and glue packed values along byte boundaries for the containment and
adjacency laws. Laws are in `Silmaril.Prelude.PossibleString.PackedSlice.Thms`. -/

@[expose] public section

namespace Silmaril.PossibleString.PackedSlice

/-- Packed little-endian values allowed by a byte point on a span. -/
def read (p : BytePoint) (s : Span.Absolute) : Set (PackedNat (8 * s.length)) :=
  packPointWindowLE p s.start s.length

/-- The packed value `v` is allowed by `p` on the span `s`. -/
def Agrees (p : BytePoint) (s : Span.Absolute) (v : PackedNat (8 * s.length)) : Prop :=
  v ∈ read p s

/-- The `length` bytes of `v` from byte `offset`, as a packed value. -/
def sub {bits : Nat} (v : PackedNat bits) (offset length : Nat) : PackedNat (8 * length) :=
  PackedNat.ofListLEWrap ((v.toListLE.drop offset).take length)

/-- The low piece `a` followed by the high piece `b`, at the width of the joined span. -/
def join {n k : Nat} (a : PackedNat (8 * n)) (b : PackedNat (8 * k)) : PackedNat (8 * (n + k)) :=
  ⟨(PackedNat.join a b).val, by rw [Nat.mul_add]; exact (PackedNat.join a b).isLt⟩

end Silmaril.PossibleString.PackedSlice
