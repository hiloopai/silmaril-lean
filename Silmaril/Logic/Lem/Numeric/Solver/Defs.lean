module

public import Silmaril.Logic.Lem.Numeric.Defs
public import Init.Grind.Ring.CommSolver

/-! # Sufficient polynomial tests for Lem length constraints -/

@[expose] public section

namespace Silmaril.Logic.Lem.Numeric.Solver

open Core (NumExpr)
open Lean.Grind.CommRing (Expr Mon Poly)

variable {n k l : Nat}

def reflect : NumExpr k → Expr
  | .var i => .var i.val
  | .lit v => .natCast v
  | .add x y => .add (reflect x) (reflect y)
  | .mul x y => .mul (reflect x) (reflect y)

/-- The signed polynomial for `b - a`. No truncated natural subtraction. -/
def gap (a b : NumExpr k) : Poly := (Expr.sub (reflect b) (reflect a)).toPoly

def nonneg : Poly → Bool
  | .num z => decide (0 ≤ z)
  | .add z _ p => decide (0 ≤ z) && nonneg p

/-- To use `u ≤ v`, check that the goal gap dominates `v - u`. -/
def usingBound (a b u v : NumExpr k) : Bool :=
  nonneg (gap (.add a v) (.add b u))

def usingRange (a b : NumExpr k) : Constraint k → Bool
  | .le u v => usingBound a b u v
  | .eq u v => usingBound a b u v || usingBound a b v u

def le (cs : List (Constraint k)) (a b : NumExpr k) : Bool :=
  nonneg (gap a b) || cs.any (usingRange a b)

/-- Failure means unknown. Equality checks both orientations. -/
def proves (cs : List (Constraint k)) : Constraint k → Bool
  | .le a b => le cs a b
  | .eq a b => le cs a b && le cs b a

/-- Propose a natural polynomial for a difference. The caller rechecks the equation. -/
def monomial : Mon → NumExpr k
  | .unit => .lit 1
  | .mult p m =>
      if h : p.x < k then
        Nat.repeat (fun a => .mul (.var ⟨p.x, h⟩) a) p.k (monomial m)
      else .lit 0

def polynomial (divisor : Nat) : Poly → NumExpr k
  | .num z => .lit (z.toNat / divisor)
  | .add z m p => .add (.mul (.lit (z.toNat / divisor)) (monomial m)) (polynomial divisor p)

/-- Solve `start + width = stop`, optionally using an expected result size. -/
def width? (cs : List (Constraint k)) (start stop : NumExpr k)
    (expected : Option (NumExpr k) := none) : Option (NumExpr k) :=
  let width := expected.getD (polynomial 1 (gap start stop))
  if proves cs (.eq (.add start width) stop) then some width else none

/-- Each equation pairs a callee size with a caller size. -/
abbrev Equations (l k : Nat) := List (NumExpr l × NumExpr k)

def Solves (eqs : Equations l k) (μ : Assignment l) (ν : Assignment k) : Prop :=
  ∀ e ∈ eqs, e.1.eval μ = e.2.eval ν

/-- Probe an affine equation, then *prove* that the formal size has that shape.
The coefficient must be positive so the equation determines the parameter. -/
def pivot? (i : Fin l) (e : NumExpr l × NumExpr k) : Option (NumExpr k) :=
  let offset := e.1.eval fun _ => 0
  let scale := (e.1.eval fun j => if i = j then 1 else 0) - offset
  let affine := NumExpr.add (.lit offset) (.mul (.lit scale) (.var i))
  if 0 < scale ∧ proves [] (.eq e.1 affine) then
    some (polynomial scale (gap (.lit offset) e.2))
  else none

/-- Recover a symbolic substitution from independent pivots. Recheck *all*
equations, including nonlinear ones, repeated parameters and nonexact division. -/
def solve? (cs : List (Constraint k)) (eqs : Equations l k) : Option (Fin l → NumExpr k) :=
  let picks := Vector.ofFn fun i => eqs.findSome? (pivot? i)
  if found : ∀ i, (picks[i.val]).isSome then
    let σ := fun i => (picks[i.val]).get (found i)
    if eqs.all (fun e => proves cs (.eq (e.1.subst σ) e.2)) then some σ else none
  else none

/-- Check every nominal slot, recursively, before conversion under the current ranges. -/
def compatible (cs : List (Constraint k)) : Ty n k → Ty n k → Bool
  | .param i, .param j => i == j
  | .bool, .bool | .nat, .nat => true
  | .list a, .list b => compatible cs a b
  | .arr a b, .arr a' b' | .prod a b, .prod a' b' =>
      compatible cs a a' && compatible cs b b'
  | .named c ws as, .named d vs bs =>
      if h : c = d then
        decide (∀ i, proves cs (.eq (ws i) (vs (h ▸ i)))) &&
        decide (∀ i, compatible cs (as i) (bs (h ▸ i)))
      else false
  | _, _ => false
termination_by structural a _ => a

end Silmaril.Logic.Lem.Numeric.Solver
