module

public import Silmaril.Prelude.TaggedSegments.C2Thms

@[expose] public section

namespace Silmaril.TaggedSegments

abbrev Sized (n : Nat) := {bs : List UInt8 // bs.length = n}

def sizedAppendEquiv (m k : Nat) : Sized m × Sized k ≃ Sized (m + k) where
  toFun pair := ⟨pair.1.1 ++ pair.2.1, by
    rw [List.length_append, pair.1.2, pair.2.2]⟩
  invFun bytes :=
    (⟨bytes.1.take m, by
        rw [List.length_take, bytes.2]
        simp⟩,
      ⟨bytes.1.drop m, by
        rw [List.length_drop, bytes.2]
        omega⟩)
  left_inv pair := by
    apply Prod.ext
    · apply Subtype.ext
      exact List.take_left' pair.1.2
    · apply Subtype.ext
      exact List.drop_left' pair.1.2
  right_inv bytes := by
    apply Subtype.ext
    simp

def flatProdEquiv {A B C D : Type} (left : A ≃ C) (right : B ≃ D) :
    A × B ≃ C × D where
  toFun pair := (left pair.1, right pair.2)
  invFun pair := (left.symm pair.1, right.symm pair.2)
  left_inv pair := by cases pair; simp
  right_inv pair := by cases pair; simp

def flatPayloadEquiv : {n : Nat} → {Ann Tag : Type} →
    (layout : Layout Ann Tag n) → Payload ByteLeaves Ann Tag layout ≃ Sized n
  | _, _, _, .empty =>
      { toFun := fun _ => ⟨[], rfl⟩
        invFun := fun _ => ()
        left_inv := by intro x; cases x; rfl
        right_inv := by
          intro x
          apply Subtype.ext
          exact (List.eq_nil_of_length_eq_zero x.2).symm }
  | _, _, _, .leaf _ _ _ => Equiv.refl _
  | _, _, _, .node _ (m := m) (n := k) left right =>
      show (Payload ByteLeaves _ _ left × Payload ByteLeaves _ _ right) ≃ Sized (m + k) from
        (flatProdEquiv (flatPayloadEquiv left) (flatPayloadEquiv right)).trans
          (sizedAppendEquiv m k)

def flatByteSigmaEquiv {F : LeafFamily.{0}} {Ann Tag : Type} (n : Nat)
    (iso : ByteLeafIso F) :
    Segment F Ann Tag n ≃ (Σ _layout : Layout Ann Tag n, Sized n) :=
  (segmentSigmaEquiv n).trans <|
    (Segment.sigmaPayloadEquiv iso.toLeafIso n).trans <|
      { toFun := fun value => ⟨value.1, flatPayloadEquiv value.1 value.2⟩
        invFun := fun value => ⟨value.1, (flatPayloadEquiv value.1).symm value.2⟩
        left_inv := by intro value; simp
        right_inv := by intro value; simp }

noncomputable def packedFlatByteSigmaEquiv {Ann Tag : Type} (n : Nat) :
    PackedSegment Ann Tag n ≃ (Σ _layout : Layout Ann Tag n, Sized n) :=
  flatByteSigmaEquiv n packedByteIso

end Silmaril.TaggedSegments
