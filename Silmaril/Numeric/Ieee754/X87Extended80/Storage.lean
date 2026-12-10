module

/-! # The x87 double-extended register image -/

@[expose] public section

namespace Silmaril.Numeric.Ieee754

/-- All 80 bits of an x87 double-extended encoding. Equality compares the
stored words, including the sign of zero, the explicit integer bit and NaN payloads. -/
structure X87Extended80 where
  /-- Sign in bit 15, biased exponent in bits 14–0. -/
  signExp : UInt16
  /-- Explicit integer bit in bit 63, trailing significand in bits 62–0. -/
  significand : UInt64
  deriving DecidableEq, Repr

namespace X87Extended80

/-- Concatenate the words without interpreting or canonicalizing them. -/
def toBits (x : X87Extended80) : BitVec 80 :=
  x.signExp.toBitVec ++ x.significand.toBitVec

/-- Split the register image, retaining even unsupported encodings. -/
def ofBits (b : BitVec 80) : X87Extended80 :=
  ⟨⟨b.extractLsb' 64 16⟩, ⟨b.extractLsb' 0 64⟩⟩

/-- Pack the low 15 bits of the biased exponent and the low 64 bits of the
significand independently. The caller supplies the integer bit. -/
def pack (s : Bool) (e m : Nat) : X87Extended80 :=
  ⟨⟨BitVec.ofBool s ++ BitVec.ofNat 15 e⟩, ⟨BitVec.ofNat 64 m⟩⟩

def sign (x : X87Extended80) : Bool := x.signExp.toBitVec.getLsbD 15
def exponent (x : X87Extended80) : Nat := (x.signExp.toBitVec.extractLsb' 0 15).toNat
def integerBit (x : X87Extended80) : Bool := x.significand.toBitVec.getLsbD 63

def zero (s : Bool) : X87Extended80 := pack s 0 0
def infinity (s : Bool) : X87Extended80 := pack s 0x7FFF 0x8000000000000000

/-- The x87 real indefinite, a negative quiet NaN. -/
def indefinite : X87Extended80 := pack true 0x7FFF 0xC000000000000000

/-! Direct projections for clients that already hold a packed register. -/

def signOfBits (b : BitVec 80) : Bool := b.getLsbD 79
def exponentOfBits (b : BitVec 80) : Nat := (b.extractLsb' 64 15).toNat

end X87Extended80
end Silmaril.Numeric.Ieee754
