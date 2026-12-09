module

public import Silmaril.Parse.ByteParse.FixedInt.Defs
public import Silmaril.Parse.ByteParse.Thms
import Silmaril.Proofs.Parse.ByteParse.FixedInt.Basic

@[expose] public section

namespace Silmaril.Parse.ByteParse.FixedInt

variable {order : Endian} {width : Nat}

instance unsignedLawful (order : Endian) (width : Nat) : (unsigned order width).Lawful :=
  Proofs.Parse.ByteParse.FixedInt.unsignedLawful order width

instance signedLawful (order : Endian) (width : Nat) : (signed order width).Lawful :=
  Proofs.Parse.ByteParse.FixedInt.signedLawful order width

/-- The encoding of every width-indexed word is accepted by the unsigned grammar. -/
theorem encode_unsigned (order : Endian) {width : Nat} (word : BitVec (8 * width)) :
    (unsigned order width).G (encode order word) word :=
  Proofs.Parse.ByteParse.FixedInt.encode_unsigned order word

/-- Encoding a representable signed value gives bytes accepted with that value. -/
theorem encode_signed (order : Endian) {width : Nat} (hwidth : 0 < width) {value : Int}
    (hmin : -2 ^ (8 * width - 1) ≤ value) (hmax : value < 2 ^ (8 * width - 1)) :
    (signed order width).G (encode order (BitVec.ofInt (8 * width) value)) value :=
  Proofs.Parse.ByteParse.FixedInt.encode_signed order hwidth hmin hmax

/-- An unsigned field reads back at its width regardless of the following bytes. -/
theorem unsigned_prefix {wire : Bytes} {word : BitVec (8 * width)}
    (h : (unsigned order width).G wire word) (rest : Bytes) :
    (unsigned order width).parse ⟨(wire ++ rest).toArray⟩ (wire ++ rest).length 0 = .ok word width :=
  Proofs.Parse.ByteParse.FixedInt.unsigned_prefix h rest

/-- A signed field reads back at its width regardless of the following bytes. -/
theorem signed_prefix {wire : Bytes} {value : Int} (h : (signed order width).G wire value)
    (rest : Bytes) :
    (signed order width).parse ⟨(wire ++ rest).toArray⟩ (wire ++ rest).length 0 = .ok value width :=
  Proofs.Parse.ByteParse.FixedInt.signed_prefix h rest

/-- Whole-input unsigned parsing agrees with the prefix value when the suffix is empty. -/
theorem unsigned_exact {wire : Bytes} {word : BitVec (8 * width)}
    (h : (unsigned order width).G wire word) (rest : Bytes) :
    runAll (unsigned order width).parse ⟨(wire ++ rest).toArray⟩ =
      if rest.isEmpty then .ok word else .error ⟨width, .trailing⟩ :=
  Proofs.Parse.ByteParse.FixedInt.unsigned_exact h rest

/-- Whole-input signed parsing agrees with the prefix value when the suffix is empty. -/
theorem signed_exact {wire : Bytes} {value : Int} (h : (signed order width).G wire value)
    (rest : Bytes) :
    runAll (signed order width).parse ⟨(wire ++ rest).toArray⟩ =
      if rest.isEmpty then .ok value else .error ⟨width, .trailing⟩ :=
  Proofs.Parse.ByteParse.FixedInt.signed_exact h rest

/-- A short unsigned field reaches the end of a valid window. -/
theorem unsigned_short {bs : ByteArray} {stop pos : Nat}
    (hpos : pos ≤ stop) (hstop : stop ≤ bs.size) (hshort : stop < pos + width) :
    (unsigned order width).parse bs stop pos = .err ⟨stop, .eof⟩ :=
  Proofs.Parse.ByteParse.FixedInt.unsigned_short hpos hstop hshort

/-- A short signed field reaches the end of a valid window. -/
theorem signed_short {bs : ByteArray} {stop pos : Nat}
    (hpos : pos ≤ stop) (hstop : stop ≤ bs.size) (hshort : stop < pos + width) :
    (signed order width).parse bs stop pos = .err ⟨stop, .eof⟩ :=
  Proofs.Parse.ByteParse.FixedInt.signed_short hpos hstop hshort

/-- Two's-complement interpretation subtracts the modulus when the sign bit is set. -/
theorem signed_of_unsigned {bs : ByteArray} {stop pos next : Nat} {word : BitVec (8 * width)}
    (h : (unsigned order width).parse bs stop pos = .ok word next) :
    (signed order width).parse bs stop pos = .ok
      (if word.msb then (word.toNat : Int) - (2 ^ (8 * width) : Nat) else word.toNat) next :=
  Proofs.Parse.ByteParse.FixedInt.signed_of_unsigned h

end Silmaril.Parse.ByteParse.FixedInt
