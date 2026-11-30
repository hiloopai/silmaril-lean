module

public import Silmaril.Logic.LinArith.Defs
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-!
# Exact integer linear constraint certificates

Use the same sparse rows as the rational relaxation. Integer assignments are
evaluated with exact integer arithmetic and repeated coefficients contribute
once per list entry. This fragment consists of conjunctions of non-strict
linear inequalities. A split certificate supplies Farkas weights for both
rational branches of one exhaustive integer split. Rejected evidence leaves the
query unresolved. The checkers consume supplied evidence, with no search,
optimization or certificate completeness claim.
-/

namespace Silmaril.Logic.LinArith.Integer

abbrev Assignment := ℕ → ℤ

/-- Interpret an integer assignment in the rational relaxation. -/
def Assignment.toRat (x : Assignment) : ℕ → ℚ := fun j => (x j : ℚ)

/-- The integer left-hand side of an existing sparse row. -/
def eval (row : Ineq) (x : Assignment) : ℤ :=
  (row.coeffs.map fun entry => entry.2 * x entry.1).sum

def Holds (row : Ineq) (x : Assignment) : Prop :=
  eval row x ≤ row.bound

def Satisfies (rows : System) (x : Assignment) : Prop :=
  ∀ row ∈ rows, Holds row x

def Feasible (rows : System) : Prop :=
  ∃ x : Assignment, Satisfies rows x

/-- Check an integer model by evaluating each input row. -/
def checkAssignment (rows : System) (x : Assignment) : Bool :=
  rows.all fun row => decide (eval row x ≤ row.bound)

/-- Append the branch assumption. False selects `x j ≤ k`. True selects
`x j ≥ k + 1`. Both branches use the existing rational row semantics. -/
def splitBranch (rows : System) (j : ℕ) (k : ℤ) (above : Bool) : System :=
  rows ++ [if above then ⟨[(j, -1)], -(k + 1)⟩ else ⟨[(j, 1)], k⟩]

/-- Each weight list is in input row order, followed by the branch row. -/
structure SplitCertificate where
  index : ℕ
  bound : ℤ
  atMost : List ℤ
  above : List ℤ

/-- Check both rational refutations against their generated branch systems. -/
def checkSplit (rows : System) (cert : SplitCertificate) : Bool :=
  checkCert (splitBranch rows cert.index cert.bound false) cert.atMost &&
    checkCert (splitBranch rows cert.index cert.bound true) cert.above

end Silmaril.Logic.LinArith.Integer
