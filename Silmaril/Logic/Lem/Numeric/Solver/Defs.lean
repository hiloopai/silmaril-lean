module

public import Silmaril.Logic.Lem.Numeric.Defs
public import Lean.Meta.Sym.Arith.Poly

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

/-- The normalizer puts a term of highest degree first. Keep the pair
reducible in the kernel for both the degree limit and exact division. -/
def leading : Poly → Mon × Int
  | .num z => (.unit, z)
  | .add z m _ => (m, z)

/-- Orient premises as nonnegative differences. For width synthesis
only use equations, whose differences vanish. -/
def rows (equationsOnly : Bool) : Constraint k → List Poly
  | .le a b => if equationsOnly then [] else [gap a b]
  | .eq a b => [gap a b, gap b a]

/-- A positive multiple of the original gap, less a nonnegative
combination of oriented premises. -/
structure Residual where
  poly : Poly
  scale : Nat

namespace Residual

/-- Choose the first coefficient that prevents a direct proof. -/
def deficit : Poly → Option (Mon × Nat)
  | .num z => if z < 0 then some (.unit, z.natAbs) else none
  | .add z m p => if z < 0 then some (m, z.natAbs) else deficit p

def coefficient (m : Mon) : Poly → Int
  | .num z => if m == .unit then z else 0
  | .add z m' p => if m == m' then z else coefficient m p

/-- Cancel a negative coefficient by scaling both polynomials to
the least common multiple of the coefficient magnitudes. -/
def cancel? (p : Residual) (term : Mon × Nat) (row : Poly) : Option Residual :=
  let c := (-coefficient term.1 row).toNat
  let g := Nat.gcd c term.2
  let b := c / g
  let a := term.2 / g
  if b > 0 then
    some ⟨(p.poly.mulConst b).combine (row.mulConst (-(a : Int))), b * p.scale⟩
  else none

/-- Match a negative premise term against a proper multiple in the
goal. Include the constant term, for example to use `1 ≤ stride`. -/
def factors (target : Mon) : Poly → List Mon
  | .num z => if z < 0 && target != .unit then [target] else []
  | .add z m p =>
    let rest := factors target p
    if z < 0 && m != target && m.divides target then target.div m :: rest else rest

/-- Multiply only premises, never the goal, by a possibly zero monomial.
Do not generate rows above the total degree of the original goal. -/
def candidates (rs : List Poly) (target : Mon) (degree : Nat) : List Poly :=
  if degree == 0 then rs else rs ++ rs.flatMap fun r =>
    let d := (leading r).1.degree
    ((factors target r).filter (fun m => m.degree + d ≤ degree)).map (fun m => r.mulMon 1 m)

/-- Breadth-first search. The budget counts visited residuals,
including repeats. Never keep more pending branches than can be visited. -/
def search (rs : List Poly) (fuel : Nat) (seen : List Poly) (todo : List Residual)
    (degree := 0) : Option Residual :=
  match fuel, todo with
  | 0, _ | _, [] => none
  | fuel+1, p :: todo =>
    if nonneg p.poly then some p
    else if seen.contains p.poly then search rs fuel seen todo degree
    else
      let children := match deficit p.poly with
        | none => []
        | some term => (candidates rs term.1 degree).filterMap (p.cancel? term)
      search rs fuel (p.poly :: seen) ((todo ++ children).take fuel) degree

end Residual

/-- Keep constant multipliers first. For nonlinear goals, retry with
monomial multipliers and the same per-pass budget. -/
def remainder? (cs : List (Constraint k)) (a b : NumExpr k)
    (equationsOnly := false) (fuel := 64) : Option Residual :=
  let rs := cs.flatMap (rows equationsOnly)
  let goal := gap a b
  let start := [⟨goal, 1⟩]
  Residual.search rs fuel [] start <|>
    let degree := (leading goal).1.degree
    if degree > 1 then Residual.search rs fuel [] start degree else none

def le (cs : List (Constraint k)) (a b : NumExpr k) : Bool :=
  nonneg (gap a b) || cs.any (usingRange a b) || (!cs.isEmpty && (remainder? cs a b).isSome)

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

/-- Solve `start + width = stop`. Without an expected size, try the
direct difference, then eliminate negative terms via declared equalities.
Recheck the original equation even if division lost a remainder. -/
def width? (cs : List (Constraint k)) (start stop : NumExpr k)
    (expected : Option (NumExpr k) := none) : Option (NumExpr k) :=
  let check := fun w => if proves cs (.eq (.add start w) stop) then some w else none
  match expected with
  | some w => check w
  | none => check (polynomial 1 (gap start stop)) <|> do
    let p ← remainder? cs start stop true
    check (polynomial p.scale p.poly)

/-- Propose a natural polynomial by long division. Subtract a multiple of
the entire divisor each time, including for strides such as `s + 1`. -/
def quotient? (d p : Poly) (fuel := 64) : Option (NumExpr k) :=
  if p == .num 0 then some (.lit 0) else
  match fuel with
  | 0 => none
  | fuel+1 => do
    let (x, a) := leading d
    let (y, b) := leading p
    guard (a > 0 && b > 0 && b % a == 0 && x.divides y)
    let m := y.div x
    let c := b / a
    let rest ← quotient? d (p.combine (d.mulMon (-c) m)) fuel
    return .add (.mul (.lit c.toNat) (monomial m)) rest

/-- Solve `stride * count = total` only when the stride is provably
positive. An equation can expose the product behind a named width.
Check each proposed count against the original total. -/
def factor? (cs : List (Constraint k)) (stride total : NumExpr k) : Option (NumExpr k) :=
  if proves cs (.le (.lit 1) stride) then
    let d := (reflect stride).toPoly
    let sides := cs.flatMap fun c => match c with
      | .eq a b => [a, b]
      | .le .. => []
    (total :: sides).findSome? fun t =>
      (quotient? d (reflect t).toPoly).filter fun q => proves cs (.eq (.mul stride q) total)
  else none

/-- Each equation pairs a callee size with a caller size. -/
abbrev Equations (l k : Nat) := List (NumExpr l × NumExpr k)

def Solves (eqs : Equations l k) (μ : Assignment l) (ν : Assignment k) : Prop :=
  ∀ e ∈ eqs, e.1.eval μ = e.2.eval ν

/-- Keep a directly observed slot verbatim. Otherwise probe an affine
equation, then *prove* that the formal size has that shape.
The coefficient must be positive so the equation determines the parameter. -/
def pivot? (i : Fin l) (e : NumExpr l × NumExpr k) : Option (NumExpr k) :=
  if e.1 = .var i then some e.2 else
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
