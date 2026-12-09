module

public import Silmaril.Prelude.TaggedSegments.AdvancedThms

/-! # C2 public equivalences

This module gives the public representation equivalence needed by validators. It keeps the
layout index explicit and changes only the dependent payload. A `ByteLeafIso` records the
pointwise equivalence to sized byte lists and its compatibility law.
-/

@[expose] public section

namespace Silmaril.TaggedSegments

universe u

def ByteLeaves : LeafFamily.{0} where
  Leaf n := {bs : List UInt8 // bs.length = n}
  bytes x := x.1
  get x i := x.1[i.1]'(by rw [x.2]; exact i.2)
  length_bytes x := x.2
  get_eq_bytes x i := rfl

structure ByteLeafIso (F : LeafFamily.{0}) where
  equiv : (n : Nat) → LeafFamily.Leaf F n ≃ LeafFamily.Leaf ByteLeaves n
  bytes_eq : {n : Nat} → (x : LeafFamily.Leaf F n) →
    LeafFamily.bytes ByteLeaves ((equiv n) x) = LeafFamily.bytes F x

def ByteLeafIso.toLeafIso {F : LeafFamily.{0}} (iso : ByteLeafIso F) :
    Segment.LeafIso F ByteLeaves :=
  { equiv := iso.equiv, bytes_eq := iso.bytes_eq }

def packedToBytes {n : Nat} (value : PackedNat (8 * n)) :
    LeafFamily.Leaf ByteLeaves n :=
  ⟨value.toListLE, by rw [PackedNat.length_toListLE]; omega⟩

theorem packedToBytes_injective {n : Nat} : Function.Injective (@packedToBytes n) := by
  intro x y h
  apply PackedNat.toListLE_injective (by omega)
  exact congrArg Subtype.val h

theorem packedToBytes_surjective {n : Nat} : Function.Surjective (@packedToBytes n) := by
  intro bytes
  let value : PackedNat (8 * n) := PackedNat.ofListLEWrap bytes.1
  refine ⟨value, ?_⟩
  apply Subtype.ext
  change value.toListLE = bytes.1
  have hs := PackedNat.ofListLE?_eq_some_ofListLEWrap
    (bits := 8 * n) (bs := bytes.1) (by simp [bytes.2])
  rw [PackedNat.toListLE_of_ofListLE? hs, bytes.2]
  simp

noncomputable def packedByteIso : ByteLeafIso PackedLeaves where
  equiv _n := Equiv.ofBijective packedToBytes
    ⟨packedToBytes_injective, packedToBytes_surjective⟩
  bytes_eq _x := rfl

def segmentSigmaEquiv {F : LeafFamily.{0}} {Ann Tag : Type} (n : Nat) :
    Segment F Ann Tag n ≃ (Σ layout : Layout Ann Tag n, Payload F Ann Tag layout) where
  toFun segment := ⟨segment.layout, segment.payload⟩
  invFun value := ⟨value.1, value.2⟩
  left_inv _segment := rfl
  right_inv _value := rfl

def byteSigmaEquiv {F : LeafFamily.{0}} {Ann Tag : Type} (n : Nat) (iso : ByteLeafIso F) :
    Segment F Ann Tag n ≃
      (Σ layout : Layout Ann Tag n, Payload ByteLeaves Ann Tag layout) :=
  (segmentSigmaEquiv n).trans (Segment.sigmaPayloadEquiv iso.toLeafIso n)

abbrev PackedByteLeafIso := ByteLeafIso PackedLeaves

def packedByteSigmaEquiv {Ann Tag : Type} (n : Nat) (iso : PackedByteLeafIso) :
    PackedSegment Ann Tag n ≃
      (Σ layout : Layout Ann Tag n, Payload ByteLeaves Ann Tag layout) :=
  byteSigmaEquiv n iso

noncomputable def packedByteSigmaEquivDefault {Ann Tag : Type} (n : Nat) :
    PackedSegment Ann Tag n ≃
      (Σ layout : Layout Ann Tag n, Payload ByteLeaves Ann Tag layout) :=
  packedByteSigmaEquiv n packedByteIso

end Silmaril.TaggedSegments

