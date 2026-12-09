module

public import Silmaril.Prelude.Stream.Finite.Bytes.Defs
public import Silmaril.Prelude.Stream.Finite.Thms
import Silmaril.Proofs.Prelude.Stream.Finite.Bytes

/-! # Byte-aligned lists and finite streams are equivalent -/

@[expose] public section

namespace Silmaril.Streams.ByteAligned

@[simp] theorem bitLength_ofBytes (xs : List UInt8) :
    (ofBytes xs).val.bitLength = 8 * xs.length := rfl

theorem bitLength_eq (s : ByteAligned) : s.val.bitLength = 8 * s.byteLength :=
  Proofs.Prelude.Stream.Finite.bitLength_eq s

@[simp] theorem length_toBytes (s : ByteAligned) : s.toBytes.length = s.byteLength :=
  List.length_ofFn

theorem getElem_toBytes (s : ByteAligned) (i : Nat) (h : i < s.toBytes.length) :
    s.toBytes[i] = s.val.bits.toBytes.get i := List.getElem_ofFn h

@[simp] theorem toBytes_ofBytes (xs : List UInt8) : (ofBytes xs).toBytes = xs :=
  Proofs.Prelude.Stream.Finite.toBytes_ofBytes xs

@[simp] theorem ofBytes_toBytes (s : ByteAligned) : ofBytes s.toBytes = s :=
  Proofs.Prelude.Stream.Finite.ofBytes_toBytes s

/-- Valid byte-aligned streams and lists of bytes carry the same information. -/
def listEquiv : ByteAligned ≃ List UInt8 :=
  ⟨toBytes, ofBytes, ofBytes_toBytes, toBytes_ofBytes⟩

end Silmaril.Streams.ByteAligned

namespace Silmaril.Streams.ByteAlignedView

theorem normalize_eq_iff (s t : ByteAlignedView) :
    s.normalize = t.normalize ↔ prefixSetoid.r s t :=
  Proofs.Prelude.Stream.Finite.alignedView_normalize_eq_iff s t

@[simp] theorem normalize_ofBytes (xs : List UInt8) :
    (ofBytes xs).normalize = ByteAligned.ofBytes xs :=
  Proofs.Prelude.Stream.Finite.alignedView_normalize_ofBytes xs

@[simp] theorem toBytes_ofBytes (xs : List UInt8) : (ofBytes xs).toBytes = xs := by
  simp [toBytes]

/-- At aligned EOF, the raw prefix quotient is equivalent to a list of bytes. -/
def prefixQuotientEquiv : Quotient prefixSetoid ≃ List UInt8 where
  toFun := Quotient.lift toBytes (fun s t h =>
    congrArg ByteAligned.toBytes ((normalize_eq_iff s t).mpr h))
  invFun := fun xs => Quotient.mk _ (ofBytes xs)
  left_inv := Quotient.ind (fun s => Quotient.sound (by
    apply (normalize_eq_iff _ _).mp
    exact (normalize_ofBytes s.toBytes).trans (ByteAligned.ofBytes_toBytes s.normalize)))
  right_inv := toBytes_ofBytes

end Silmaril.Streams.ByteAlignedView
