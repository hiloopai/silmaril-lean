module

public import Silmaril.X86.Intrinsics.FP.Defs

@[expose] public section

namespace Silmaril.X86.Intrinsics

open Numeric.Ieee754

/-- A k destination has one bit per element, least significant first.
For the architectural image zero-extend this result to 64 bits. -/
def maskBits {n} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

namespace FP

variable {bits : Nat} {F : Std.Interchange} (p : FP bits F)

/-- MIN/MAX use the x86 second-operand rule even for zeros and signaling NaNs. -/
def extremum (isMax : Bool) (x y : Binary F) : Result (Binary F) :=
  ofOutcome F (Std.minMax F.encoding (Std.Isa.x86SSE.nan F.encoding)
    .x86 isMax x.fields y.fields)

def minMax (isMax : Bool) (x y : BitVec bits) (form : Form bits := .packed)
    (m : Mask := .all) (old : BitVec bits := x) (sae : Bool := false) :=
  p.run form x old m sae fun i => extremum isMax (p.read x i) (p.read y i)

/-- Intel CMPPD predicate table. Bit 4 inverts signaling without changing the truth table. -/
def signaling (imm : BitVec 8) : Bool :=
  (imm.getLsbD 0 != imm.getLsbD 1) != imm.getLsbD 4

def predicate (imm : BitVec 8) (ord : Option Ordering) : Bool :=
  let eq := ord == some .eq
  let lt := ord == some .lt
  let gt := ord == some .gt
  match imm.toNat % 16 with
  | 0 => eq
  | 1 => lt
  | 2 => lt || eq
  | 3 => ord.isNone
  | 4 => !eq
  | 5 => !lt
  | 6 => !(lt || eq)
  | 7 => ord.isSome
  | 8 => eq || ord.isNone
  | 9 => !(gt || eq)
  | 10 => !gt
  | 11 => false
  | 12 => lt || gt
  | 13 => gt || eq
  | 14 => gt
  | _ => true

def test (imm : BitVec 8) (x y : Binary F) : Result Bool :=
  (Binary.compareOp (signaling imm) x y).map (predicate imm)

/-- Legacy uses imm8[2:0], VEX uses imm8[4:0]. True fills the entire lane. -/
def cmp (legacy : Bool) (imm : BitVec 8) (x y : BitVec bits) (form : Form bits := .packed) :=
  let code := if legacy then imm &&& 7 else imm
  p.run form x x .all false fun i =>
    (test code (p.read x i) (p.read y i)).map fun b => ⟨if b then -1 else 0⟩

/-- An inactive k destination bit always clears. Scalar comparison clears all upper bits. -/
def testK (form : Form bits) (m : Mask) (sae : Bool)
    (f : p.Index → Result Bool) (i : p.Index) : Result Bool :=
  if form.copies i.val || !m.active i.val then .pure false
  else if sae then .pure (f i).value else f i

def writeK (form : Form bits) (m : Mask) (sae : Bool) (f : p.Index → Result Bool) :
    Output (bits / (F.w + F.t + 1)) (bits / (F.w + F.t + 1)) :=
  let r := p.testK form m sae f
  ⟨maskBits fun i => (r i).value, fun i => (r i).flags⟩

def cmpK (imm : BitVec 8) (x y : BitVec bits) (form : Form bits := .packed)
    (m : Mask := .all) (sae : Bool := false) :=
  p.writeK form m sae fun i => test imm (p.read x i) (p.read y i)

/-- COMI/UCOMI return the order and exception flags. None denotes unordered.
The caller can recover ZF, PF and CF using the SDM table. -/
def comi (quiet : Bool) (x y : Binary F) (sae : Bool := false) : Result (Option Ordering) :=
  let r := Binary.compareOp (!quiet) x y
  if sae then .pure r.value else r

/-- VFPCLASS with DAZ off. A negative subnormal matches both bits 5 and 6. -/
def classTest (imm : BitVec 8) (x : Binary F) : Bool :=
  match x.datum with
  | .nan s => imm.getLsbD (if s then 7 else 0)
  | .inf neg => imm.getLsbD (if neg then 4 else 3)
  | .fin neg mag =>
    if mag = 0 then imm.getLsbD (if neg then 2 else 1)
    else (imm.getLsbD 5 && x.fields.exp == 0) || (imm.getLsbD 6 && neg)

def classK (imm : BitVec 8) (x : BitVec bits) (form : Form bits := .packed)
    (m : Mask := .all) :=
  p.writeK form m false fun i => .pure (classTest imm (p.read x i))

end FP
end Silmaril.X86.Intrinsics
