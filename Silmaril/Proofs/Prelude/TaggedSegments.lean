module

public import Silmaril.Prelude.TaggedSegments.Defs

/-! Proof entry point for the dependent tagged-segment core. The computational definitions and
the short structural equations remain in the header. This module is reserved for the larger
cross-shape laws added by later increments.
-/

@[expose] public section

namespace Silmaril.Proofs.Prelude.TaggedSegments

universe u

theorem fuse_bytes {F : Silmaril.TaggedSegments.LeafFamily} {Ann Tag : Type u}
    {m k : Nat} (annotation : Option Ann)
    (left : Silmaril.TaggedSegments.Segment F Ann Tag m)
    (right : Silmaril.TaggedSegments.Segment F Ann Tag k) :
    (Silmaril.TaggedSegments.Segment.fuse annotation left right).bytes =
      left.bytes ++ right.bytes := by
  rfl

theorem bytes_length {F : Silmaril.TaggedSegments.LeafFamily} {Ann Tag : Type u} {n : Nat}
    (segment : Silmaril.TaggedSegments.Segment F Ann Tag n) :
    segment.bytes.length = n := by
  exact segment.bytes_length

end Silmaril.Proofs.Prelude.TaggedSegments
