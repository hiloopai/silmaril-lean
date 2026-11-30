module

public import Silmaril.Logic.LinArith.Integer.Defs
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

/-!
# Sparse linear and integer linear minimization

Source rows are non-strict inequalities on otherwise unrestricted variables. Target rows
are equalities on nonnegative variables. Both use the existing additive sparse row
representation. LP witnesses are rational and ILP witnesses are integer, including slacks.
Costs and additive error are rational in both cases.
-/

namespace Silmaril.Logic.LinArith.Optimization

/-- Feasible points and the cost to minimize. -/
structure Minimization (X : Type) where
  satisfies : X → Prop
  value : X → ℚ

namespace Minimization

variable {X Y : Type}

/-- At least one point satisfies the constraints. -/
def Feasible (P : Minimization X) : Prop := ∃ x, P.satisfies x

/-- A feasible point is within additive error `ε` if its cost is at most every feasible
cost plus `ε`. This definition also applies when no minimum is attained. -/
def IsApproxMin (P : Minimization X) (ε : ℚ) (x : X) : Prop :=
  0 ≤ ε ∧ P.satisfies x ∧ ∀ y, P.satisfies y → P.value x ≤ P.value y + ε

/-- A feasible point attaining the minimum. -/
def IsMin (P : Minimization X) (x : X) : Prop :=
  P.satisfies x ∧ ∀ y, P.satisfies y → P.value x ≤ P.value y

/-- Feasible witnesses can move in both directions with their costs intact. -/
structure Translation (P : Minimization X) (Q : Minimization Y) where
  lift : X → Y
  project : Y → X
  lift_satisfies : ∀ x, P.satisfies x → Q.satisfies (lift x)
  project_satisfies : ∀ y, Q.satisfies y → P.satisfies (project y)
  lift_value : ∀ x, Q.value (lift x) = P.value x
  project_value : ∀ y, P.value (project y) = Q.value y

end Minimization

/-- A sparse linear objective with a common positive denominator. Set it to `1`
for integer coefficients. The numerator uses the same sparse representation as row left sides. -/
structure Objective where
  coeffs : List (ℕ × ℤ)
  denominator : ℕ
  positive : 0 < denominator

/-- Cost in the objective's original units. -/
def Objective.eval (c : Objective) (x : ℕ → ℚ) : ℚ :=
  (Ineq.mk c.coeffs 0).eval x / (c.denominator : ℚ)

/-- The sign restriction `0 ≤ x j` in the source convention. -/
def nonnegativeRow (j : ℕ) : Ineq := ⟨[(j, -1)], 0⟩

/-- The sign restriction `x j ≤ 0` in the source convention. -/
def nonpositiveRow (j : ℕ) : Ineq := ⟨[(j, 1)], 0⟩

/-- A minimization problem with unrestricted variables and sparse `≤` rows.
Extra rows can impose sign restrictions or opposite sides of an equality. -/
structure Problem where
  rows : System
  objective : Objective

/-- Standard form with nonnegative variables and sparse equality rows. -/
structure StandardProblem where
  rows : List Ineq
  objective : Objective

def Problem.Satisfies {K : Type*} [Ring K] [LinearOrder K] (P : Problem)
    (x : ℕ → K) : Prop :=
  ∀ row ∈ P.rows, row.Sat x

def StandardProblem.Satisfies {K : Type*} [Ring K] [LinearOrder K] (P : StandardProblem)
    (y : ℕ → K) : Prop :=
  (∀ j, 0 ≤ y j) ∧ ∀ row ∈ P.rows, row.eval y = (row.bound : K)

def Problem.lp (P : Problem) : Minimization (ℕ → ℚ) :=
  ⟨P.Satisfies, P.objective.eval⟩

def Problem.ilp (P : Problem) : Minimization Integer.Assignment :=
  ⟨P.Satisfies, fun x => P.objective.eval x.toRat⟩

def StandardProblem.lp (P : StandardProblem) : Minimization (ℕ → ℚ) :=
  ⟨P.Satisfies, P.objective.eval⟩

def StandardProblem.ilp (P : StandardProblem) : Minimization Integer.Assignment :=
  ⟨P.Satisfies, fun x => P.objective.eval x.toRat⟩

/-- The keys `3*j` and `3*j+1` represent the positive and negative parts of source
variable `j`. The key `3*i+2` represents the slack for row position `i`. -/
def splitCoeffs (coeffs : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  coeffs.flatMap fun (j, a) => [(3 * j, a), (3 * j + 1, -a)]

def standardRow (i : ℕ) (row : Ineq) : Ineq :=
  ⟨(3 * i + 2, 1) :: splitCoeffs row.coeffs, row.bound⟩

/-- Introduce nonnegative variable parts and one nonnegative slack per source row. -/
def Problem.toStandard (P : Problem) : StandardProblem where
  rows := P.rows.mapIdx standardRow
  objective := { P.objective with coeffs := splitCoeffs P.objective.coeffs }

/-- Subtract the two nonnegative parts to recover a source coordinate. -/
def project {K : Type*} [Sub K] (y : ℕ → K) (j : ℕ) : K := y (3 * j) - y (3 * j + 1)

/-- Use positive and negative parts and the residual of each source row. The residual
of a missing row is zero. For feasible source points all resulting coordinates are nonnegative. -/
def Problem.lift {K : Type*} [Ring K] [LinearOrder K] (P : Problem) (x : ℕ → K)
    (k : ℕ) : K :=
  match k % 3 with
  | 0 => max (x (k / 3)) 0
  | 1 => max (-x (k / 3)) 0
  | _ => match P.rows[k / 3]? with
    | some row => (row.bound : K) - row.eval x
    | none => 0

end Silmaril.Logic.LinArith.Optimization
