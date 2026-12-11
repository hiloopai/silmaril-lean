module

public import Silmaril.X86.Datatype.Catalog.Rows
public import Silmaril.Numeric.Ieee754.Decimal
public import Silmaril.Numeric.Ieee754.X87Extended80.Defs

/-! # Datatype validation under explicit implementation premises

Availability and restrictions are inputs. No feature detection or instruction
effects are inferred from a diagram. Raw codecs are independent of these checks.
-/

@[expose] public section

namespace Silmaril.X86.Datatype

open Numeric Numeric.Ieee754

inductive Availability where
  | available | reservedFormat | unimplemented | featureDisabled
  deriving DecidableEq, Repr

inductive Unused where
  | unspecified | mustBeZero
  deriving DecidableEq, Repr

def Unused.rejects (rule : Unused) (v : Nat) : Bool :=
  rule == .mustBeZero && v != 0

/-- Premises for one layout. A vendor/revision can supply these separately for each row. -/
structure Profile (bits : Nat) where
  availability : Availability
  reserved : BitVec bits → Bool := fun _ => false
  inactive : Unused := .unspecified
  bcdUnused : Unused := .unspecified

abbrev Implementation := (r : Row) → Profile r.layout.bits

/-- An interpretation of the diagrams alone. No claim that any CPU implements them all. -/
def Profile.diagram {bits : Nat} : Profile bits := { availability := .available }

inductive Issue where
  | reservedFormat | unimplemented | featureDisabled | reservedEncoding
  | unsupportedExtended | invalidDigit | decimalIndefinite
  deriving DecidableEq, Repr

namespace Bcd

def count : Bcd → Nat
  | .unpacked => 1
  | .pair => 2
  | .x87 => 18

/-- Least significant nibble first, including malformed digits. -/
def digits (b : Bcd) (x : BitVec b.bits) : List Nat :=
  (List.range b.count).map fun i => (x.extractLsb' (4 * i) 4).toNat

def unused (b : Bcd) (x : BitVec b.bits) : Nat :=
  match b with
  | .unpacked => (x.extractLsb' 4 4).toNat
  | .pair => 0
  | .x87 => (x.extractLsb' 72 7).toNat

/-- Intel SDM vol. 1, §4.7, Table 4-4. Indefinite has no decimal value. -/
def issue? (b : Bcd) (rule : Unused) (x : BitVec b.bits) : Option Issue :=
  if b == .x87 && x.toNat == 0xFFFFC000000000000000 then some .decimalIndefinite
  else if rule.rejects (b.unused x) then some .reservedEncoding
  else if (b.digits x).all (· < 10) then none
  else some .invalidDigit

end Bcd

/-- Every encoding is a payload, including NaNs. Independent of profile restrictions. -/
def Scalar.allPatterns : Scalar → Bool
  | .integer .. | .half | .single | .double => true
  | .extended | .decimal _ => false

def Scalar.issue? (rule : Unused) : (a : Scalar) → BitVec a.width → Option Issue
  | .extended, x =>
    if (X87Extended80.ofBits x).canonical?.isSome then none else some .unsupportedExtended
  | .decimal b, x => b.issue? rule x
  | _, _ => none

/-- Successful interpretations. Floating-point carriers retain signs and NaN payloads.
BCD uses an exact base-ten coefficient at exponent zero, with a separate sign. -/
inductive Value where
  | integer (n : Int)
  | half (x : Binary16)
  | single (x : Binary32)
  | double (x : Binary64)
  | extended (x : X87Extended80)
  | decimal (negative : Bool) (magnitude : Decimal.Number)
  deriving DecidableEq, Repr

/-- Interpret an intrinsically admissible scalar. The x87 reading is 80387+. -/
def Scalar.interpret (s : Signedness) (rule : Unused) :
    (a : Scalar) → (x : BitVec a.width) → a.issue? rule x = none → Value
  | .integer w fixed, x, _ => .integer (Integer.toInt (format := w.format (fixed.getD s)) ⟨x⟩)
  | .half, x, _ => .half ⟨x⟩
  | .single, x, _ => .single ⟨x⟩
  | .double, x, _ => .double ⟨x⟩
  | .extended, x, _ => .extended (X87Extended80.ofBits x)
  | .decimal b, x, _ =>
    .decimal (b == .x87 && x.getLsbD 79)
      ⟨(b.digits x).foldr (fun d acc => d + 10 * acc) 0, 0⟩

namespace Layout

/-- Bits above the active prefix, shifted down to bit zero. -/
def upper (l : Layout) (x : BitVec l.bits) : Nat := x.toNat >>> (l.active * l.scalar.width)

/-- Availability precedes image reservations, which precede active scalar checks. -/
def issue? (l : Layout) (p : Profile l.bits) (x : BitVec l.bits) : Option Issue :=
  match p.availability with
  | .reservedFormat => some .reservedFormat
  | .unimplemented => some .unimplemented
  | .featureDisabled => some .featureDisabled
  | .available =>
    if p.reserved x || p.inactive.rejects (l.upper x) then some .reservedEncoding
    else if l.scalar.allPatterns then none
    else (List.finRange (l.bits / l.scalar.width)).findSome? fun i =>
      if i.val < l.active then l.scalar.issue? p.bcdUnused (l.lanes.get x i) else none

def valid (l : Layout) (p : Profile l.bits) (x : BitVec l.bits) : Bool :=
  (l.issue? p x).isNone

/-- Decode only active slots of accepted images. Always retain the original image for re-encoding. -/
def decode? (l : Layout) (p : Profile l.bits) (s : Signedness) (x : BitVec l.bits)
    (i : l.lanes.Index) : Option Value :=
  if l.valid p x && i.val < l.active then
    let y := l.lanes.get x i
    if h : l.scalar.issue? p.bcdUnused y = none then
      some (l.scalar.interpret s p.bcdUnused y h)
    else none
  else none

end Layout
end Silmaril.X86.Datatype
