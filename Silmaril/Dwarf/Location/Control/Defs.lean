module

public import Silmaril.Dwarf.Location.Control.Stack.Defs

/-!
# Bounded DWARF local expressions

The transition relation below uses instruction membership, byte coordinates
and equations on stack contents. It does not invoke the program interpreter.
-/

@[expose] public section

namespace Silmaril.Dwarf.Location.Control

def Unary.Rel (m : Machine) (x z : Nat) : Unary → Prop
  | .add k => (x + k) % m.size.modulus = z
  | .load n => Expr.eval m none (.load n (.address x)) = .ok z
  | .complement => m.size.modulus - 1 - x = z
  | .neg => 2 * x ≠ m.size.modulus ∧ m.size.wrap (-(x : Int)) = z
  | .abs => 2 * x ≠ m.size.modulus ∧ (m.size.asSigned x).natAbs = z

def Arithmetic.Rel (size : Size) (x y z : Nat) : Arithmetic → Prop
  | .ordinary b => b.apply size x y = .ok z
  | .div => y ≠ 0 ∧ ¬ (2 * x = size.modulus ∧ y = size.modulus - 1) ∧
      size.wrap ((size.asSigned x).tdiv (size.asSigned y)) = z
  | .mod => y ≠ 0 ∧ x % y = z
  | .shra => y < size.bits ∧ size.wrap ((size.asSigned x) / (2 ^ y)) = z

/-- A taken jump uses signed equality in byte coordinates. -/
def Jump (next : Nat) (d : Int) (stack : List Nat) (t : State) : Prop :=
  (t.ip : Int) = (next : Int) + d ∧ t.stack = stack ∧ t.value = false

/-- Successful stack effects. In particular a conditional branch consumes
its condition on both paths, and a pick preserves the original stack. -/
def Effect (m : Machine) (fb : Option Nat) (next : Nat) (t : State) :
    Action → List Nat → Prop
  | .push e, s => ∃ x, e.eval m fb = .ok x ∧ t = ⟨next, x :: s, false⟩
  | .unary u, x :: s => ∃ z, u.Rel m x z ∧ t = ⟨next, z :: s, false⟩
  | .binary b, y :: x :: s => ∃ z, b.Rel m.size x y z ∧ t = ⟨next, z :: s, false⟩
  | .pick n, s => ∃ x, s[n]? = some x ∧ t = ⟨next, x :: s, false⟩
  | .drop, _ :: s => t = ⟨next, s, false⟩
  | .swap, x :: y :: s => t = ⟨next, y :: x :: s, false⟩
  | .rot, x :: y :: z :: s => t = ⟨next, y :: z :: x :: s, false⟩
  | .nop, s => t = ⟨next, s, false⟩
  | .stackValue, x :: s => t = ⟨next, x :: s, true⟩
  | .skip d, s => Jump next d s t
  | .bra d, x :: s => (x = 0 ∧ t = ⟨next, s, false⟩) ∨ (x ≠ 0 ∧ Jump next d s t)
  | _, _ => False

def Step (p : Program) (m : Machine) (fb : Option Nat) (s t : State) : Prop :=
  ∃ i ∈ p.code, i.pos = s.ip ∧ Effect m fb i.next t i.op s.stack

/-- Termination in exactly n instruction steps, independent of a fuel limit. -/
inductive Execution (p : Program) (m : Machine) (fb : Option Nat) : Nat → State → State → Prop
  | done (s : State) (atEnd : s.ip = p.stop) : Execution p m fb 0 s s
  | more {n : Nat} {s u t : State} (first : Step p m fb s u)
      (rest : Execution p m fb n u t) : Execution p m fb (n + 1) s t

/-- A local evaluates only at a matching width, and only a nonempty final
stack supplies a result. An ordinary result names memory. -/
def Evaluates (p : Program) (m : Machine) (fb : Option Nat) (steps : Nat) (r : Result) : Prop :=
  p.size = m.size ∧ ∃ t x xs, Execution p m fb steps ⟨0, [], false⟩ t ∧
    t.stack = x :: xs ∧ r = if t.value then .value x else .memory x

/-- Witnessed by an actual terminating execution and independent local observation. -/
def TrueWithin (p : Program) (m : Machine) (fb : Option Nat) (fuel : Nat)
    (e : Expected) : Prop :=
  ∃ n ≤ fuel, ∃ r, Evaluates p m fb n r ∧ LocalTrue r.describe m fb e

end Silmaril.Dwarf.Location.Control
