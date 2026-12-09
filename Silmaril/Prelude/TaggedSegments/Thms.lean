module

public import Silmaril.Prelude.TaggedSegments.Defs
public import Silmaril.Prelude.PackedNat.Bytes.Thms
import Silmaril.Proofs.Prelude.TaggedSegments

/-! # Laws for dependent tagged segments

The generic laws state byte-length indexing, sigma factorization under a per-size leaf
equivalence, and byte-preserving fusion. The packed specialization uses `PackedNat (8 * n)`
with the existing little-endian byte codec.
-/

@[expose] public section

namespace Silmaril.TaggedSegments

universe u

def PackedLeaves : LeafFamily.{0} where
  Leaf n := PackedNat (8 * n)
  bytes x := x.toListLE
  get x i := x.getByte i
  length_bytes x := by
    rw [PackedNat.length_toListLE]
    omega
  get_eq_bytes x i := by
    have hlen : i.1 < x.toListLE.length := by
      rw [PackedNat.length_toListLE]
      omega
    exact (PackedNat.getElem_toListLE x hlen).symm

abbrev PackedSegment (Ann : Type) (Tag : Type) (n : Nat) :=
  Segment PackedLeaves Ann Tag n

def packedLeaf {Ann Tag : Type} {n : Nat} (annotation : Option Ann) (tag : Option Tag)
    (payload : PackedNat (8 * n)) : PackedSegment Ann Tag n := by
  change PackedNat (8 * n) at payload
  exact ⟨.leaf annotation tag n, payload⟩

abbrev PackedLeafProjection (Ann : Type) (Tag : Type) :=
  Segment.LeafProjection PackedLeaves Ann Tag

theorem PackedLeaves.byte_length {n : Nat} (x : PackedLeaves.Leaf n) :
    x.toListLE.length = n := by
  change PackedNat (8 * n) at x
  rw [PackedNat.length_toListLE]
  omega

theorem Segment.bytes_length_eq (F : LeafFamily) {Ann Tag : Type u} {n : Nat}
    (segment : Segment F Ann Tag n) : segment.bytes.length = n :=
  Proofs.Prelude.TaggedSegments.bytes_length segment

theorem Segment.fuse_bytes {F : LeafFamily} {Ann Tag : Type u} {m k : Nat}
    (annotation : Option Ann) (left : Segment F Ann Tag m) (right : Segment F Ann Tag k) :
    (Segment.fuse annotation left right).bytes = left.bytes ++ right.bytes :=
  Proofs.Prelude.TaggedSegments.fuse_bytes annotation left right

theorem Segment.sigma_bytes {F G : LeafFamily} {Ann Tag : Type u} {n : Nat}
    (iso : Segment.LeafIso F G)
    (x : Σ layout : Layout Ann Tag n, Payload F _ _ layout) :
    Segment.bytesPayload (F := G) x.1
        (Segment.sigmaPayloadEquiv iso n x |>.2) =
      Segment.bytesPayload (F := F) x.1 x.2 :=
  Segment.bytes_sigmaPayloadEquiv iso x

end Silmaril.TaggedSegments
