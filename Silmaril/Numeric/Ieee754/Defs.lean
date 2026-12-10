module

public import Silmaril.Numeric.Ieee754.Std.Encoding

/-!
# Concrete binary floating-point values

`Binary F` stores the whole interchange encoding. The operators use nearest,
ties to even, gradual underflow and a positive canonical quiet NaN for
arithmetic NaN results. The functions ending in `With` take a direction and
return the same kind of value together with the five IEEE flags. Tininess is
detected after rounding. There is no mutable environment.

Equality compares bits. Use `Binary.equal` for IEEE numeric equality.
-/

@[expose] public section

namespace Silmaril.Numeric.Ieee754

/-- A sign bit, biased exponent and trailing significand, indexed by their format. -/
structure Binary (F : Std.Interchange) where
  bits : BitVec (F.w + F.t + 1)
  deriving DecidableEq, Repr

abbrev Binary16 := Binary Std.Interchange.binary16
abbrev Binary32 := Binary Std.Interchange.binary32
abbrev Binary64 := Binary Std.Interchange.binary64
abbrev Binary128 := Binary Std.Interchange.binary128
abbrev BFloat16 := Binary Std.Interchange.bfloat16

/-- E5M2 with signed zeros, infinities and NaNs (bias 15). -/
def Std.Interchange.e5m2 : Std.Interchange := ⟨5, 2, by decide, by decide⟩

abbrev Float8E5M2 := Binary Std.Interchange.e5m2

/-- Lossless change of carrier, including both zeros and every NaN encoding. -/
def Binary32.equivF32 : Binary32 ≃ F32 where
  toFun x := ⟨UInt32.ofBitVec x.bits⟩
  invFun x := ⟨x.bits.toBitVec⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Like `Binary32.equivF32`, this identifies encodings only. -/
def Binary64.equivF64 : Binary64 ≃ F64 where
  toFun x := ⟨UInt64.ofBitVec x.bits⟩
  invFun x := ⟨x.bits.toBitVec⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace Binary

variable {F : Std.Interchange}

def fields (x : Binary F) : Std.Fields := .ofNat F.encoding x.bits.toNat

/-- Decode the value and NaN signaling class. Payloads remain accessible in `bits`. -/
def datum (x : Binary F) : Std.Datum := F.decode x.fields

/-- Quiet numeric equality, discarding flags. Both zeros compare equal and NaNs are unordered. -/
def equal (x y : Binary F) : Bool := x.datum.compareValue y.datum == some .eq

/-- Deliver an exact outcome, retaining flags and encoding NaNs canonically. -/
def deliver (F : Std.Interchange) (mode : RoundingMode) (e : Std.Exact ℚ) : Result (Binary F) :=
  let p := Std.deliverQ F.fmt .afterRounding mode e
  ⟨⟨.ofNat _ ((F.encode p.1).toNat F.encoding)⟩, p.2⟩

/-- Round a signed rational once. Rational zero gives positive zero. -/
def ofRatWith (mode : RoundingMode) (q : ℚ) : Result (Binary F) :=
  deliver F mode (.num (decide (q < 0)) |q|)

instance (n : Nat) : OfNat (Binary F) n := ⟨(ofRatWith .nearestTiesToEven n).value⟩

/-- Lean's rational scientific literal is exact. The Boolean is the exponent sign. -/
instance : OfScientific (Binary F) where
  ofScientific m s e := (ofRatWith .nearestTiesToEven (OfScientific.ofScientific m s e : ℚ)).value

/-- Negation toggles only the sign bit, including on zeros and signaling NaNs. -/
instance : Neg (Binary F) := ⟨fun x => ⟨x.bits ^^^ BitVec.ofNat _ (2 ^ (F.w + F.t))⟩⟩

def addWith (mode : RoundingMode) (x y : Binary F) : Result (Binary F) :=
  deliver F mode (Std.exactAdd mode x.datum y.datum)

def subWith (mode : RoundingMode) (x y : Binary F) : Result (Binary F) :=
  deliver F mode (Std.exactSub mode x.datum y.datum)

def mulWith (mode : RoundingMode) (x y : Binary F) : Result (Binary F) :=
  deliver F mode (Std.exactMul x.datum y.datum)

def divWith (mode : RoundingMode) (x y : Binary F) : Result (Binary F) :=
  deliver F mode (Std.exactDiv x.datum y.datum)

instance : Add (Binary F) := ⟨fun x y => (addWith .nearestTiesToEven x y).value⟩
instance : Sub (Binary F) := ⟨fun x y => (subWith .nearestTiesToEven x y).value⟩
instance : Mul (Binary F) := ⟨fun x y => (mulWith .nearestTiesToEven x y).value⟩
instance : Div (Binary F) := ⟨fun x y => (divWith .nearestTiesToEven x y).value⟩

end Binary
end Silmaril.Numeric.Ieee754
