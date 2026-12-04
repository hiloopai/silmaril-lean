module

public import Silmaril.Prelude.TaggedSegments.Advanced
public import Silmaril.Prelude.TaggedSegments.Thms
public import Silmaril.Prelude.PossibleString.PackedSlice.Defs

@[expose] public section

namespace Silmaril.TaggedSegments.Segment

def arithmeticRank : {n : Nat} → {Ann Tag : Type} → Layout Ann Tag n → Nat
  | _, _, _, .empty => 0
  | _, _, _, .leaf _ _ _ => 0
  | _, _, _, .node _ left right => 1 + arithmeticRank left + arithmeticRank right

def packedValueArithmetic {n : Nat} (payload : LeafFamily.Leaf PackedLeaves n) :
    PackedNat (8 * n) := by
  change PackedNat (8 * n) at payload
  exact payload

/-- Leaf-local packed slicing. The termination measure is proof-erased. The runtime path
descends only through nodes touched by the requested window. -/
def packedSliceArithmeticPayload : {n : Nat} → {Ann Tag : Type} →
    (layout : Layout Ann Tag n) → Payload PackedLeaves Ann Tag layout →
    (off len : Nat) → Option (PackedNat (8 * len))
  | _, _, _, .empty, _, _, _ => none
  | _, _, _, .leaf _ _ size, payload, off, len =>
      if h : off + len ≤ size then
        some (Silmaril.PossibleString.PackedSlice.sub
          (packedValueArithmetic payload) off len)
      else none
  | _, _, _, .node _ (m := m) (n := k) left right, payload, off, len =>
      if h : off + len ≤ m + k then
        if hleft : off + len ≤ m then
          packedSliceArithmeticPayload left payload.1 off len
        else if hright : m ≤ off then
          packedSliceArithmeticPayload right payload.2 (off - m) len
        else
          let leftLen := m - off
          let rightLen := len - leftLen
          match packedSliceArithmeticPayload left payload.1 off leftLen,
              packedSliceArithmeticPayload right payload.2 0 rightLen with
          | some l, some r =>
              have hlen : leftLen + rightLen = len := by omega
              hlen ▸ some (Silmaril.PossibleString.PackedSlice.join l r)
          | _, _ => none
      else none
termination_by _ _ _ layout _ _ _ => arithmeticRank layout
decreasing_by
  all_goals
    simp [arithmeticRank]
    omega

def packedSliceArithmetic? {Ann Tag : Type} {n : Nat}
    (segment : PackedSegment Ann Tag n) (off len : Nat) :
    Option (PackedNat (8 * len)) :=
  if h : off + len ≤ n then
    if hlen : len = 0 then
      some ⟨0, by simpa [hlen] using (Nat.two_pow_pos 0)⟩
    else packedSliceArithmeticPayload segment.layout segment.payload off len
  else none

end Silmaril.TaggedSegments.Segment

