module

public import Silmaril.Prelude.Stream.Fixed.Defs
public import Mathlib.Logic.Equiv.Defs
public import Silmaril.Prelude.PackedNat.Bytes.Thms
import Silmaril.Proofs.Prelude.Stream.Fixed.Basic

/-! # Fixed-width stream equivalences and observations -/

@[expose] public section

namespace Silmaril.Streams.FixedBits

variable {width bytes : Nat}

@[simp] theorem toBitVec_ofBitVec (x : BitVec width) : (ofBitVec x).toBitVec = x :=
  Proofs.Prelude.Stream.Fixed.toBitVec_ofBitVec x

@[simp] theorem ofBitVec_toBitVec (s : FixedBits width) : ofBitVec s.toBitVec = s :=
  Proofs.Prelude.Stream.Fixed.ofBitVec_toBitVec s

/-- The MSB-first equivalence at any width, including zero. -/
def bitVecEquiv (width : Nat) : FixedBits width ≃ BitVec width :=
  ⟨toBitVec, ofBitVec, ofBitVec_toBitVec, toBitVec_ofBitVec⟩

/-- The same MSB-first word as a bounded natural number, at any bit width. -/
def packedWordEquiv (width : Nat) : FixedBits width ≃ PackedNat width :=
  (bitVecEquiv width).trans ⟨PackedNat.ofBitVec, PackedNat.toBitVec,
    PackedNat.toBitVec_ofBitVec, PackedNat.ofBitVec_toBitVec⟩

@[simp] theorem get_ofBitVec (x : BitVec width) (i : Nat) :
    (ofBitVec x).val.bits.get i = x.getMsbD i := rfl

theorem toList_ofBitVec (x : BitVec width) :
    (ofBitVec x).val.toList = List.ofFn (fun i : Fin width => x.getMsbD i) := rfl

theorem toBitVec_cat {m n : Nat} (s : FixedBits m) (t : FixedBits n) :
    (s.cat t).toBitVec = s.toBitVec ++ t.toBitVec :=
  Proofs.Prelude.Stream.Fixed.toBitVec_cat s t

theorem toBitVec_slice (s : FixedBits width) (start count : Nat)
    (h : start + count ≤ width) :
    (s.slice start count h).toBitVec = s.toBitVec.extractLsb' (width - (start + count)) count :=
  Proofs.Prelude.Stream.Fixed.toBitVec_slice s start count h

@[simp] theorem toBytes_toByteAligned_ofPackedLE (x : PackedNat (8 * bytes)) :
    (ofPackedLE x).toByteAligned.toBytes = x.toListLE :=
  Proofs.Prelude.Stream.Fixed.toBytes_toByteAligned_ofPackedLE x

@[simp] theorem toListLE_toPackedLE (s : FixedBits (8 * bytes)) :
    s.toPackedLE.toListLE = s.toByteAligned.toBytes :=
  Proofs.Prelude.Stream.Fixed.toListLE_toPackedLE s

@[simp] theorem ofPackedLE_toPackedLE (s : FixedBits (8 * bytes)) :
    ofPackedLE s.toPackedLE = s :=
  Proofs.Prelude.Stream.Fixed.ofPackedLE_toPackedLE s

@[simp] theorem toPackedLE_ofPackedLE (x : PackedNat (8 * bytes)) :
    (ofPackedLE x).toPackedLE = x :=
  Proofs.Prelude.Stream.Fixed.toPackedLE_ofPackedLE x

/-- The byte-lane equivalence for streams of exactly `bytes` octets. -/
def packedLEEquiv (bytes : Nat) : FixedBits (8 * bytes) ≃ PackedNat (8 * bytes) :=
  ⟨toPackedLE, ofPackedLE, ofPackedLE_toPackedLE, toPackedLE_ofPackedLE⟩

/-- Read a byte directly at its logical offset. -/
theorem getByte_toPackedLE (s : FixedBits (8 * bytes)) {i : Nat} (hi : i < bytes) :
    s.toPackedLE.getByte i = s.val.bits.toBytes.get i :=
  Proofs.Prelude.Stream.Fixed.getByte_toPackedLE s hi

/-- Expanding a packed lane reads its bits in MSB-first order. -/
theorem get_ofPackedLE (x : PackedNat (8 * bytes)) {i : Nat} (hi : i < bytes)
    (j : Nat) (hj : j < 8) :
    (ofPackedLE x).val.bits.get (8 * i + j) = (x.getByte i).toNat.testBit (7 - j) :=
  Proofs.Prelude.Stream.Fixed.get_ofPackedLE x hi j hj

/-- Changing between whole-word and little-endian byte readings reverses the
lane index and preserves the bits within each lane. -/
theorem getByte_word_reverse (s : FixedBits (8 * bytes)) {i : Nat} (hi : i < bytes) :
    (packedWordEquiv (8 * bytes) s).getByte (bytes - 1 - i) = s.toPackedLE.getByte i :=
  Proofs.Prelude.Stream.Fixed.getByte_word_reverse s hi

end Silmaril.Streams.FixedBits
