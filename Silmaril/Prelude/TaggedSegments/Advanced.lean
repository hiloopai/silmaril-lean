module

public import Silmaril.Prelude.TaggedSegments.Thms

/-! # Checked byte-oriented follow-ons

These operations are additive to the core API. They expose checked arbitrary byte windows for
packed validator prototypes, plus a byte-only split and reconstruction result. The indexed
lookup path remains `Segment.get`, which does not use these window operations.
-/

@[expose] public section

namespace Silmaril.TaggedSegments.Segment

universe u

variable {F : LeafFamily} {Ann Tag : Type u} {n : Nat}

def ByteEq (left right : Segment F Ann Tag n) : Prop := left.bytes = right.bytes

def sliceBytes? (segment : Segment F Ann Tag n) (off len : Nat) : Option (List UInt8) :=
  if _h : off + len ≤ n then some ((segment.bytes.drop off).take len) else none

def splitBytes? (segment : Segment F Ann Tag n) (cut : Nat) :
    Option (List UInt8 × List UInt8) :=
  if _h : cut ≤ n then
    some ((segment.bytes.take cut, segment.bytes.drop cut))
  else none

def packedSlice? {Ann Tag : Type} {n : Nat} (segment : PackedSegment Ann Tag n)
    (off len : Nat) : Option (PackedNat (8 * len)) :=
  if _h : off + len ≤ n then
    PackedNat.ofListLE? ((segment.bytes.drop off).take len)
  else none

def packedSplitAt? {Ann Tag : Type} {n : Nat} (segment : PackedSegment Ann Tag n) (cut : Nat) :
    Option (PackedNat (8 * cut) × PackedNat (8 * (n - cut))) :=
  if _h : cut ≤ n then
    match packedSlice? segment 0 cut, packedSlice? segment cut (n - cut) with
    | some left, some right => some (left, right)
    | _, _ => none
  else none

end Silmaril.TaggedSegments.Segment

