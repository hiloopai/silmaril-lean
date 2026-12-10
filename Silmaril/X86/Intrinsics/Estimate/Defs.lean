module

public import Silmaril.X86.Intrinsics.Special.Defs

/-! Input classification and packed delivery for estimate instructions.
An ordinary estimate is supplied explicitly. See the accuracy contract. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.Estimate

open Numeric.Ieee754

inductive Accuracy where
  | legacy | bits14 | bits28 | half
  deriving DecidableEq, Repr

inductive Op where
  | reciprocal (accuracy : Accuracy)
  | reciprocalSqrt (accuracy : Accuracy)
  | exp2
  deriving DecidableEq, Repr

def Op.er : Op → Bool
  | .reciprocal .bits28 | .reciprocalSqrt .bits28 | .exp2 => true
  | _ => false

def Op.legacy : Op → Bool
  | .reciprocal .legacy | .reciprocalSqrt .legacy => true
  | _ => false

/-- Relative error tolerance on ordinary results after delivery. -/
def Op.tolerance (op : Op) (F : Std.Interchange) : ℚ :=
  match op with
  | .exp2 => 1 / 2^23
  | .reciprocal a | .reciprocalSqrt a =>
    match a with
    | .legacy => 3 / 2^13
    | .bits14 => 1 / 2^14
    | .bits28 => if F.t == 23 then 1 / 2^23 else 1 / 2^28
    | .half => 1 / 2^11 + 1 / 2^14

variable {F : Std.Interchange} {bits : Nat}

/-- Tables 5-16–18, 5-24–28 and 8-3–10 specify exact powers of two.
For reciprocal square root the exponent must be even. -/
def powerCase (root neg : Bool) (mag : ℚ) : Option (Result (Binary F)) :=
  let e := Std.Grid.floorLog2 mag
  if mag = 2 ^ e ∧ (root = false ∨ e % 2 = 0) then
    let one : Binary F := if neg then -1 else 1
    some (.pure (one.scaleB (if root then -(e / 2) else -e)))
  else none

/-- Forced results before consulting a candidate. DAZ/FTZ are off except
where the opcode unconditionally flushes. -/
def forced (op : Op) (x : Binary F) : Option (Result (Binary F)) :=
  let inf := FP.Special.infinity F
  match x.datum with
  | .nan _ => some (FP.Special.quiet x)
  | .inf neg => some <| match op with
    | .reciprocal _ => .pure (if neg then -0 else 0)
    | .reciprocalSqrt _ => if neg then FP.Special.indefinite F else .pure 0
    | .exp2 => .pure (if neg then 0 else inf false)
  | .fin neg mag =>
    if mag == 0 || ((op.legacy || op.er) && x.fields.exp == 0) then
      some (if op == .exp2 then .pure 1 else ⟨inf neg, Flags.singleton .divisionByZero⟩)
    else match op with
      | .reciprocalSqrt _ =>
        if neg then some (FP.Special.indefinite F)
        else if op.legacy then none else powerCase true false mag
      | .reciprocal .bits28 =>
        if mag > (2 : ℚ) ^ (-F.fmt.emin) then some (.pure (if neg then -0 else 0))
        else powerCase false neg mag
      | .reciprocal .bits14 | .reciprocal .half =>
        if mag ≤ (2 : ℚ) ^ (-(F.fmt.emax : Int) - 1) then some (.pure (inf neg))
        else powerCase false neg mag
      | .reciprocal .legacy => none
      | .exp2 =>
        let v := if neg then -mag else mag
        if v ≥ F.fmt.emax + 1 then some ⟨inf false, Flags.singleton .overflow⟩
        else if v < F.fmt.emin then some (.pure 0)
        else if v.den == 1 then some (.pure ((1 : Binary F).scaleB v.num))
        else none

def finish (op : Op) (z : Binary F) : Result (Binary F) :=
  if (op.er || op.legacy) && z.fields.exp == 0 then .pure (if z.fields.sign then -0 else 0)
  else if op == .exp2 && z.fields.exp == 2^F.w - 1 && z.fields.frac == 0 then
    ⟨z, Flags.singleton .overflow⟩
  else .pure z

def eval (op : Op) (candidate : Binary F → Binary F) (x : Binary F) : Result (Binary F) :=
  match forced op x with
  | some r => if op.er then r else .pure r.value
  | none => finish op (candidate x)

/-- Nearest-even mathematical candidate for the reciprocal families.
For a positive root input, round the square root of the exact reciprocal. -/
def inverseCandidate (root : Bool) (x : Binary F) : Binary F :=
  if root then
    match x.datum with
    | .fin false mag =>
      let r := Std.sqrtQ F.fmt .afterRounding .nearestTiesToEven (.fin false (1 / mag))
      Binary.ofFields F (F.encode r.1)
    | _ => (FP.Special.indefinite F).value
  else (Binary.divWith .nearestTiesToEven 1 x).value

def run (p : FP bits F) (op : Op) (candidate : Binary F → Binary F)
    (upper x old : BitVec bits) (form : Form bits := .packed) (m : Mask := .all)
    (sae : Bool := false) :=
  p.run form upper old m sae fun i => eval op candidate (p.read x i)

end Silmaril.X86.Intrinsics.Estimate
