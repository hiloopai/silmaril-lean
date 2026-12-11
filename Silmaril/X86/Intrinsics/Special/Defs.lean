module

public import Silmaril.X86.Intrinsics.Convert.Defs

/-! AVX-512 exponent, significand, range and fractional-grid operations. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.FP

open Numeric.Ieee754

namespace Special

variable {F : Std.Interchange}

def quiet (x : Binary F) : Result (Binary F) :=
  ofOutcome F (Std.Isa.x86SSE.convert F.encoding F.encoding .nearestTiesToEven x.fields)

def indefinite (F : Std.Interchange) : Result (Binary F) :=
  ofOutcome F (F.encoding.defaultNaN true, { invalidOperation := true })

def infinity (F : Std.Interchange) (neg : Bool) : Binary F :=
  Binary.ofFields F (F.encode (.inf neg))

/-- Unlike IEEE logB, GETEXP maps zero to negative infinity without raising divide by zero. -/
def exponent (x : Binary F) : Result (Binary F) :=
  if x.datum.isNaN then quiet x else .pure x.logBResult.value

def mantissa (imm : BitVec 8) (x : Binary F) : Result (Binary F) :=
  let neg := x.fields.sign && !imm.getLsbD 2
  let one : Binary F := if neg then -1 else 1
  match x.datum with
  | .nan _ => quiet x
  | .inf s => if s && imm.getLsbD 3 then indefinite F else .pure one
  | .fin s mag =>
    if mag = 0 then .pure one
    else if s && imm.getLsbD 3 then indefinite F
    else
      let e := Std.Grid.floorLog2 mag
      let norm := mag / 2 ^ e
      let halve := match imm.toNat % 4 with
        | 0 => false
        | 1 => e % 2 != 0
        | 2 => true
        | _ => decide (norm ≥ 3 / 2)
      Binary.deliver F .nearestTiesToEven (.num neg (if halve then norm / 2 else norm))

/-- Round on the 2^-M grid. REDUCE subtracts the grid point under the same
direction. The scaled intermediate uses an exact rational to avoid overflow. -/
def grid (reduce : Bool) (imm : BitVec 8) (supplied : RoundingMode)
    (x : Binary F) : Result (Binary F) :=
  match x.datum with
  | .nan _ => quiet x
  | .inf _ => .pure (if reduce then ⟨0⟩ else x)
  | .fin s mag =>
    let rc := Convert.direction imm supplied
    let scale : ℚ := 2 ^ (imm.toNat / 16)
    let rounded := (Std.roundIntMag rc s (mag * scale) : ℚ) / scale
    let r := if reduce then Binary.deliver F rc (Std.exactSub rc x.datum (.fin s rounded))
      else Binary.deliver F rc (.num s rounded)
    let inexact := !imm.getLsbD 3 && (r.flags.inexact || (!reduce && rounded != mag))
    ⟨r.value, { r.flags with inexact }⟩

/-- Tables 5-13 through 5-15. Signaling NaNs bypass the sign selector.
Numeric ties follow the IEEE signed extrema, including magnitude ties. -/
def range (imm : BitVec 8) (x y : Binary F) : Result (Binary F) :=
  if x.datum.isSignaling then quiet x
  else if y.datum.isSignaling then quiet y
  else
    let cmp := match imm.toNat % 4 with
      | 0 => Binary.Extremum.minimum
      | 1 => .maximum
      | 2 => .minimumMagnitude
      | _ => .maximumMagnitude
    let z := if y.datum.isNaN then x else if x.datum.isNaN then y else Binary.extremum cmp x y
    let sign := match imm.toNat / 4 % 4 with
      | 0 => x.fields.sign
      | 1 => z.fields.sign
      | 2 => false
      | _ => true
    .pure (if sign == z.fields.sign then z else -z)

/-- Table 5-29. In binary16/32/64 a finite exponent beyond ±4096
already forces overflow or tininess for every finite nonzero x. -/
def scale (rc : RoundingMode) (x y : Binary F) : Result (Binary F) :=
  match y.datum with
  | .nan _ => Op.add.eval rc x y
  | .fin s mag =>
    if x.datum.isNaN then quiet x
    else x.scaleBWith rc (max (-4096) (min 4096 ⌊if s then -mag else mag⌋))
  | .inf down =>
    match x.datum with
    | .nan true => quiet x
    | .nan false => .pure (if down then ⟨0⟩ else infinity F false)
    | .inf _ => if down then indefinite F else .pure x
    | .fin neg mag =>
      if down then .pure (if neg then -0 else 0)
      else if mag = 0 then indefinite F
      else .pure (infinity F neg)

end Special

inductive Transform where
  | getExp | getMant | rndScale | reduce | range | scaleF
  deriving DecidableEq, Repr

def Transform.eval {F : Std.Interchange} (op : Transform) (imm : BitVec 8) (rc : RoundingMode)
    (x y : Binary F) : Result (Binary F) :=
  match op with
  | .getExp => Special.exponent y
  | .getMant => Special.mantissa imm y
  | .rndScale => Special.grid false imm rc y
  | .reduce => Special.grid true imm rc y
  | .range => Special.range imm x y
  | .scaleF => Special.scale rc x y

def transform {bits F} (p : FP bits F) (op : Transform) (imm : BitVec 8) (rc : Rounding)
    (x y : BitVec bits) (form : Form bits := .packed) (m : Mask := .all)
    (old : BitVec bits := x) (sae : Bool := false) :=
  p.run form x old m (rc.sae || sae) fun i => op.eval imm rc.mode (p.read x i) (p.read y i)

namespace Special

variable {F : Std.Interchange}

def token (x : Binary F) : Nat :=
  match x.datum with
  | .nan s => if s then 1 else 0
  | .inf s => if s then 4 else 5
  | .fin s mag => if mag = 0 then 2 else if s then 6 else if mag = 1 then 3 else 7

def response (action : BitVec 4) (old x : Binary F) : Binary F :=
  let largest := Binary.ofFields F ⟨false, 2 ^ F.w - 2, 2 ^ F.t - 1⟩
  match action.toNat with
  | 0 => old
  | 1 => x
  | 2 => Binary.ofFields F (F.quiet { x.fields with exp := 2 ^ F.w - 1 })
  | 3 => (indefinite F).value
  | 4 => infinity F true
  | 5 => infinity F false
  | 6 => infinity F x.fields.sign
  | 7 => -0
  | 8 => 0
  | 9 => -1
  | 10 => 1
  | 11 => 0.5
  | 12 => 90
  | 13 => ⟨.ofNat _ (if F.t == 23 then 0x3fc90fdb else 0x3ff921fb54442d18)⟩
  | 14 => largest
  | _ => -largest

/-- Exception selection is independent of the table's response nibble. -/
def fixFlags (imm : BitVec 8) (j : Nat) : Flags :=
  let inv := match j with
    | 2 => imm.getLsbD 1
    | 3 => imm.getLsbD 3
    | 1 => imm.getLsbD 4
    | 4 => imm.getLsbD 5
    | 6 => imm.getLsbD 6
    | 5 => imm.getLsbD 7
    | _ => false
  { invalidOperation := inv,
    divisionByZero := (j == 2 && imm.getLsbD 0) || (j == 3 && imm.getLsbD 2) }

def fix (imm : BitVec 8) (old x : Binary F) (table : BitVec 32) : Result (Binary F) :=
  let j := token x
  ⟨response (table.extractLsb' (4 * j) 4) old x, fixFlags imm j⟩

end Special

/-- Binary32/64 only. Scalar upper bits come from x even for a preserve response. -/
def fixup {bits F} (p : FP bits F) (imm : BitVec 8) (d x table : BitVec bits)
    (form : Form bits := .packed) (m : Mask := .all) (sae : Bool := false) :=
  p.run form x d m sae fun i =>
    Special.fix imm (p.read d i) (p.read x i) ((p.lanes.get table i).setWidth 32)

end Silmaril.X86.Intrinsics.FP
