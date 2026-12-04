module

public import Silmaril.Prelude.TaggedSegments.Advanced
import Silmaril.Proofs.Prelude.TaggedSegments.Advanced

@[expose] public section

namespace Silmaril.TaggedSegments

theorem Segment.sliceBytes?_eq_some_iff {F : LeafFamily} {Ann Tag : Type} {n : Nat}
    (segment : Segment F Ann Tag n) (off len : Nat) (bs : List UInt8) :
    segment.sliceBytes? off len = some bs ↔
      off + len ≤ n ∧ bs = (segment.bytes.drop off).take len :=
  Proofs.Prelude.TaggedSegments.sliceBytes?_eq_some_iff segment off len bs

theorem Segment.splitBytes?_eq_some_iff {F : LeafFamily} {Ann Tag : Type} {n : Nat}
    (segment : Segment F Ann Tag n) (cut : Nat) (left right : List UInt8) :
    segment.splitBytes? cut = some (left, right) ↔
      cut ≤ n ∧ left = segment.bytes.take cut ∧ right = segment.bytes.drop cut :=
  Proofs.Prelude.TaggedSegments.splitBytes?_eq_some_iff segment cut left right


end Silmaril.TaggedSegments

