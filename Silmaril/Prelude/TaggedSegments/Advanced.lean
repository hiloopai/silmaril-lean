module

public import Silmaril.Prelude.TaggedSegments.Thms
public import Silmaril.Prelude.PossibleString.PackedSlice.Defs

/-! # Checked byte-oriented follow-ons

These operations are additive to the core API. They expose checked arbitrary byte windows for
packed validator prototypes, plus a byte-only split and reconstruction result. The indexed
lookup path remains `Segment.get`, which does not use these window operations.
-/

@[expose] public section

namespace Silmaril.TaggedSegments.Segment

universe u

variable {F : LeafFamily} {Ann Tag : Type u} {n : Nat}

def packedValue {n : Nat} (payload : LeafFamily.Leaf PackedLeaves n) : PackedNat (8 * n) := by
  change PackedNat (8 * n) at payload
  exact payload

def layoutDepth : {n : Nat} → Layout Ann Tag n → Nat
  | _, .empty => 0
  | _, .leaf _ _ _ => 0
  | _, .node _ left right => 1 + max (layoutDepth left) (layoutDepth right)

def ByteEq (left right : Segment F Ann Tag n) : Prop := left.bytes = right.bytes

def sliceBytes? (segment : Segment F Ann Tag n) (off len : Nat) : Option (List UInt8) :=
  if _h : off + len ≤ n then some ((segment.bytes.drop off).take len) else none

def splitBytes? (segment : Segment F Ann Tag n) (cut : Nat) :
    Option (List UInt8 × List UInt8) :=
  if _h : cut ≤ n then
    some ((segment.bytes.take cut, segment.bytes.drop cut))
  else none

def packedSlicePayloadFuel : (fuel : Nat) → {n : Nat} → {Ann Tag : Type} →
    (layout : Layout Ann Tag n) → Payload PackedLeaves Ann Tag layout →
    (off len : Nat) → Option (PackedNat (8 * len))
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, _, _, _, .empty, _, _, _ => none
  | fuel + 1, _, _, _, .leaf _ _ size, payload, off, len =>
      if h : off + len ≤ size then
        some (Silmaril.PossibleString.PackedSlice.sub (packedValue payload) off len)
      else none
  | fuel + 1, _, _, _, .node _ (m := m) (n := k) left right, payload, off, len =>
      if h : off + len ≤ m + k then
        if hleft : off + len ≤ m then
          packedSlicePayloadFuel fuel left payload.1 off len
        else if hright : m ≤ off then
          packedSlicePayloadFuel fuel right payload.2 (off - m) len
        else
          let leftLen := m - off
          let rightLen := len - leftLen
          match packedSlicePayloadFuel fuel left payload.1 off leftLen,
              packedSlicePayloadFuel fuel right payload.2 0 rightLen with
          | some l, some r =>
              have hlen : leftLen + rightLen = len := by omega
              hlen ▸ some (Silmaril.PossibleString.PackedSlice.join l r)
          | _, _ => none
      else none

def packedSlicePayload : {n : Nat} → {Ann Tag : Type} →
    (layout : Layout Ann Tag n) → Payload PackedLeaves Ann Tag layout →
    (off len : Nat) → Option (PackedNat (8 * len))
  := fun {_n} {_Ann _Tag} layout payload off len =>
      packedSlicePayloadFuel (layoutDepth layout + 1) layout payload off len

def packedSlice? {Ann Tag : Type} {n : Nat} (segment : PackedSegment Ann Tag n)
    (off len : Nat) : Option (PackedNat (8 * len)) :=
  if _h : off + len ≤ n then
    packedSlicePayload segment.layout segment.payload off len
  else none

def packedSplitAt? {Ann Tag : Type} {n : Nat} (segment : PackedSegment Ann Tag n) (cut : Nat) :
    Option (PackedNat (8 * cut) × PackedNat (8 * (n - cut))) :=
  if _h : cut ≤ n then
    match packedSlice? segment 0 cut, packedSlice? segment cut (n - cut) with
    | some left, some right => some (left, right)
    | _, _ => none
  else none

end Silmaril.TaggedSegments.Segment

