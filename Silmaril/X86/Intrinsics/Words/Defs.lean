module

public import Silmaril.X86.Intrinsics.Compare.Defs

/-! Packed integer arithmetic, vector bitwise operations and k registers. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics

open Datatype Numeric

structure Words (bits : Nat) (size : WordSize) : Prop where
  lanes : Packed bits size.bits

namespace Words

theorem ofWidth (w : Width) (s : WordSize) : Words w.bits s :=
  ⟨by cases w <;> cases s <;> exact ⟨by decide, by decide⟩⟩

variable {bits : Nat} {s : WordSize} (p : Words bits s)

abbrev Index := p.lanes.Index

def read (sg : Signedness) (x : BitVec bits) (i : p.Index) : Integer (s.format sg) :=
  ⟨p.lanes.get x i⟩

def write (m : Mask) (old : BitVec bits) (f : p.Index → BitVec s.bits) : BitVec bits :=
  p.lanes.pack fun i => if m.active i.val then f i else m.fallback (p.lanes.get old i)

def number (s : WordSize) (sg : Signedness) (x : BitVec s.bits) : Int :=
  (⟨x⟩ : Integer (s.format sg)).toInt

def clamp (s : WordSize) (sg : Signedness) (n : Int) : BitVec s.bits :=
  (Integer.ofIntSaturating (s.format sg) n).bits

inductive Op where
  | add | sub | mulLow | avg | abs | sign | popcnt | lzcnt | mulHrs
  | addSat (sg : Signedness) | subSat (sg : Signedness) | mulHigh (sg : Signedness)
  | min (sg : Signedness) | max (sg : Signedness)
  | land | andNot | lor | xor | eq | gt
  deriving Repr

/-- Unary operations read y. SIGN applies the sign of y to x. -/
def Op.eval (op : Op) (s : WordSize) (x y : BitVec s.bits) : BitVec s.bits :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mulLow => x * y
  | .avg => .ofNat _ ((x.toNat + y.toNat + 1) / 2)
  | .abs => if y.msb then -y else y
  | .sign => if y == 0 then 0 else if y.msb then -x else x
  | .popcnt => y.cpop
  | .lzcnt => y.clzFast
  | .mulHrs => .ofInt _ ((x.toInt * y.toInt + 0x4000) / 0x8000)
  | .addSat sg => clamp s sg (number s sg x + number s sg y)
  | .subSat sg => clamp s sg (number s sg x - number s sg y)
  | .mulHigh sg => .ofInt _ ((number s sg x * number s sg y) / 2 ^ s.bits)
  | .min sg => if number s sg x < number s sg y then x else y
  | .max sg => if number s sg x > number s sg y then x else y
  | .land => x &&& y
  | .andNot => (~~~x) &&& y
  | .lor => x ||| y
  | .xor => x ^^^ y
  | .eq => if x == y then -1 else 0
  | .gt => if x.toInt > y.toInt then -1 else 0

def arith (op : Op) (x y : BitVec bits) (m : Mask := .all) (old : BitVec bits := x) :=
  p.write m old fun i => op.eval s (p.lanes.get x i) (p.lanes.get y i)

/-- The low three bits select EQ, LT, LE, false, NE, GE, GT or true. -/
def cmp (sg : Signedness) (imm : BitVec 8) (x y : BitVec bits) (m : Mask := .all) :=
  maskBits fun i : p.Index =>
    let ord := compare (p.read sg x i).toInt (p.read sg y i).toInt
    m.active i.val && FP.predicate (imm &&& 7) (some ord)

def test (neg : Bool) (x y : BitVec bits) (m : Mask := .all) :=
  maskBits fun i : p.Index =>
    m.active i.val && ((p.lanes.get x i &&& p.lanes.get y i == 0) == neg)

def movMask (x : BitVec bits) :=
  maskBits fun i : p.Index => (p.lanes.get x i).msb

def fromMask (k : BitVec 64) : BitVec bits :=
  p.lanes.pack fun i => if k.getLsbD i.val then -1 else 0

inductive Shift where
  | left | right | arithmetic | rotateLeft | rotateRight | doubleLeft | doubleRight
  deriving Repr

/-- y supplies bits entering a double shift. Ordinary shifts saturate the count. -/
def Shift.eval {n} (op : Shift) (x y : BitVec n) (count : Nat) : BitVec n :=
  let k := count % n
  match op with
  | .left => x <<< min count n
  | .right => x >>> min count n
  | .arithmetic => x.sshiftRight (min count n)
  | .rotateLeft => x.rotateLeft k
  | .rotateRight => x.rotateRight k
  | .doubleLeft => (x <<< k) ||| (y >>> (n - k))
  | .doubleRight => (x >>> k) ||| (y <<< (n - k))

inductive Count (bits : Nat) where
  | imm (value : BitVec 8)
  | uniform (xmm : BitVec 128)
  | variableLane (image : BitVec bits)

def countAt (c : Count bits) (i : p.Index) : Nat :=
  match c with
  | .imm v => v.toNat
  | .uniform x => (x.setWidth 64).toNat
  | .variableLane x => (p.lanes.get x i).toNat

def shift (op : Shift) (count : Count bits) (x : BitVec bits) (y : BitVec bits := 0)
    (m : Mask := .all) (old : BitVec bits := x) :=
  p.write m old fun i => op.eval (p.lanes.get x i) (p.lanes.get y i) (p.countAt count i)

/-- VPTERNLOG indexes the truth table in destination, source 1, source 2 order. -/
def ternlog (imm : BitVec 8) (d x y : BitVec bits) (m : Mask := .all) :=
  p.write m d fun i => maskBits fun j : Fin s.bits =>
    let bit := fun v => ((p.lanes.get v i).getLsbD j.val).toNat
    imm.getLsbD (4 * bit d + 2 * bit x + bit y)

end Words

namespace K

inductive Op where
  | add | land | andNot | lor | xor | xnor | lnot
  deriving Repr

def eval {n} (op : Op) (x y : BitVec n) : BitVec n :=
  match op with
  | .add => x + y
  | .land => x &&& y
  | .andNot => (~~~x) &&& y
  | .lor => x ||| y
  | .xor => x ^^^ y
  | .xnor => ~~~(x ^^^ y)
  | .lnot => ~~~y

def shift {n} (left : Bool) (x : BitVec n) (imm : BitVec 8) : BitVec n :=
  if left then x <<< imm.toNat else x >>> imm.toNat

/-- KUNPCK uses the low halves, with operand one above operand two. -/
def unpack {n} (x y : BitVec (n + n)) : BitVec (n + n) :=
  x.setWidth n ++ y.setWidth n

/-- ZF and CF, in that order. For VTESTPS/PD first project each operand with movMask. -/
def test {n} (orTest : Bool) (x y : BitVec n) : Bool × Bool :=
  if orTest then (x ||| y == 0, x ||| y == -1)
  else (x &&& y == 0, (~~~x) &&& y == 0)

end K
end Silmaril.X86.Intrinsics
