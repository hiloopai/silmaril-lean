module

public import Silmaril.Dwarf.Location.Control.Code.Defs

/-! # Eager generic-word DWARF expression evaluation -/

@[expose] public section

namespace Silmaril.Dwarf.Location.Control

def Unary.apply (op : Unary) (m : Machine) (x : Nat) : Except Error Nat :=
  match op with
  | .add n => .ok ((x + n) % m.size.modulus)
  | .load n => (Expr.eval m none (.load n (.address x))).mapError .fault
  | .complement => .ok (m.size.modulus - 1 - x)
  | .neg =>
    if 2 * x = m.size.modulus then .error .signedOverflow else .ok (m.size.wrap (- (x : Int)))
  | .abs =>
    if 2 * x = m.size.modulus then .error .signedOverflow else .ok (m.size.asSigned x).natAbs

/-- x is the former second entry, y the former top. Signed division truncates
toward zero. Arithmetic right shift replicates the high bit. -/
def Arithmetic.apply (op : Arithmetic) (size : Size) (x y : Nat) : Except Error Nat :=
  match op with
  | .ordinary b => (b.apply size x y).mapError .fault
  | .div =>
    if y = 0 then .error .zeroDivisor
    else if 2 * x = size.modulus ∧ y = size.modulus - 1 then .error .signedOverflow
    else .ok (size.wrap ((size.asSigned x).tdiv (size.asSigned y)))
  | .mod =>
    if y = 0 then .error .zeroDivisor else .ok (x % y)
  | .shra =>
    if y ≥ size.bits then .error (.fault .invalidWidth)
    else .ok (size.wrap ((size.asSigned x) / (2 ^ y)))

/-- The head of the list is the top. Only the terminal stack_value sets value. -/
structure State where
  ip : Nat
  stack : List Nat
  value : Bool := false
  deriving Repr, DecidableEq

/-- One eager instruction. A checked program guarantees a nonnegative branch
target. Dropping a result cannot hide a missing machine observation. -/
def advance (m : Machine) (fb : Option Nat) (i : Instruction) (stack : List Nat) :
    Except Error State := do
  match i.op, stack with
  | .push e, s => return ⟨i.next, (← (e.eval m fb).mapError .fault) :: s, false⟩
  | .unary u, x :: s => return ⟨i.next, (← u.apply m x) :: s, false⟩
  | .binary b, y :: x :: s => return ⟨i.next, (← b.apply m.size x y) :: s, false⟩
  | .pick n, s =>
    let some x := s[n]? | throw .underflow
    return ⟨i.next, x :: s, false⟩
  | .drop, _ :: s => return ⟨i.next, s, false⟩
  | .swap, x :: y :: s => return ⟨i.next, y :: x :: s, false⟩
  | .rot, x :: y :: z :: s => return ⟨i.next, y :: z :: x :: s, false⟩
  | .nop, s => return ⟨i.next, s, false⟩
  | .stackValue, x :: s => return ⟨i.next, x :: s, true⟩
  | .skip d, s => return ⟨((i.next : Int) + d).toNat, s, false⟩
  | .bra d, x :: s =>
    let next := if x = 0 then i.next else ((i.next : Int) + d).toNat
    return ⟨next, s, false⟩
  | _, _ => throw .underflow

def step (p : Checked) (m : Machine) (fb : Option Nat) (s : State) : Except Error State :=
  match p.val.fetch s.ip with
  | none => .error .badTarget
  | some i => advance m fb i s.stack

/-- The end sentinel costs no step. Exhaustion reports an inconclusive
observation even if the current stack already contains a plausible result. -/
def run (p : Checked) (m : Machine) (fb : Option Nat) : Nat → State → Except Error State
  | 0, s => if s.ip = p.val.stop then .ok s else .error .exhausted
  | fuel + 1, s => do
    if s.ip = p.val.stop then return s
    run p m fb fuel (← step p m fb s)

inductive Result where
  | memory (addr : Nat)
  | value (word : Nat)
  deriving Repr, DecidableEq

/-- This description is valid only for the snapshot used to compute it. -/
def Result.describe : Result → Description
  | .memory a => .whole (.memory (.address a))
  | .value x => .whole (.value (.literal x))

/-- Evaluate one simple local description starting with an empty stack. -/
def eval (p : Checked) (m : Machine) (fb : Option Nat) (fuel : Nat) : Except Error Result := do
  if p.val.size != m.size then throw (.fault .invalidWidth)
  let s ← run p m fb fuel ⟨0, [], false⟩
  let x :: _ := s.stack | throw .underflow
  return if s.value then .value x else .memory x

/-- Compare the recovered location and value with the supplied expectation
using the same machine snapshot throughout. -/
def check (p : Checked) (m : Machine) (fb : Option Nat) (fuel : Nat)
    (expected : Expected) : Except Error Bool := do
  let result ← eval p m fb fuel
  (verify result.describe m fb expected).mapError .fault

end Silmaril.Dwarf.Location.Control
