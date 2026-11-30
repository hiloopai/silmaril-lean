module

public import Silmaril.Logic.LinArith.Optimization.Defs
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! # Coefficient normalization and sparse size measures -/

namespace Silmaril.Logic.LinArith.Optimization

/-- The product of the reduced denominators of a finite list of rational coefficients. -/
def commonDenominator (coeffs : List (ℕ × ℚ)) : ℕ :=
  (coeffs.map fun e => e.2.den).prod

theorem commonDenominator_pos (coeffs : List (ℕ × ℚ)) : 0 < commonDenominator coeffs := by
  induction coeffs with
  | nil => decide
  | cons e _ ih => exact Nat.mul_pos e.2.den_pos ih

/-- Scale a rational coefficient by a common denominator. The division is
exact when the coefficient's denominator divides the scale. -/
def scaleCoefficient (denominator : ℕ) (a : ℚ) : ℤ :=
  (denominator / a.den : ℕ) * a.num

/-- Clear denominators of a rational input inequality by multiplying by the
product of all denominators, including the bound's denominator. -/
def rowOfRat (coeffs : List (ℕ × ℚ)) (bound : ℚ) : Ineq :=
  let scale := bound.den * commonDenominator coeffs
  ⟨coeffs.map fun (j, a) => (j, scaleCoefficient scale a), scaleCoefficient scale bound⟩

/-- Evaluate raw rational sparse coefficients, summing every stored entry. -/
def evalRat (coeffs : List (ℕ × ℚ)) (x : ℕ → ℚ) : ℚ :=
  (coeffs.map fun (j, a) => a * x j).sum

/-- Package a rational objective with its common denominator, retaining its cost units. -/
def Objective.ofRat (coeffs : List (ℕ × ℚ)) : Objective :=
  ⟨coeffs.map fun (j, a) => (j, scaleCoefficient (commonDenominator coeffs) a),
    commonDenominator coeffs, commonDenominator_pos coeffs⟩

namespace Size

/-- The bit length of the Elias gamma code for `n+1`. -/
def natBits (n : ℕ) : ℕ := 2 * Nat.log2 (n + 1) + 1

/-- One sign bit and the framed magnitude. -/
def intBits (a : ℤ) : ℕ := 1 + natBits a.natAbs

/-- The sign and magnitude of the reduced numerator, then the framed denominator. -/
def ratBits (a : ℚ) : ℕ := intBits a.num + natBits a.den

/-- Entry count, followed by each key and coefficient. Repeated keys are counted separately. -/
def coeffBits {A : Type*} (bits : A → ℕ) (coeffs : List (ℕ × A)) : ℕ :=
  natBits coeffs.length + (coeffs.map fun (j, a) => natBits j + bits a).sum

/-- Size of a raw rational row before denominator clearing. -/
def ratRowBits (coeffs : List (ℕ × ℚ)) (bound : ℚ) : ℕ :=
  coeffBits ratBits coeffs + ratBits bound

/-- The least prefix of natural-number keys covering all mentioned coordinates, with
the empty support using a zero-length prefix. Explicit zeros still mention keys. -/
def columnCount (rows : List Ineq) (c : Objective) : ℕ :=
  (((rows.flatMap Ineq.coeffs ++ c.coeffs).map fun e => e.1 + 1).foldl max 0)

/-- The number of stored coefficient entries in the rows and objective. -/
def entryCount (rows : List Ineq) (c : Objective) : ℕ :=
  (rows.map fun row => row.coeffs.length).sum + c.coeffs.length

/-- Bit budget for the sparse form, including dimensions, the per-row framing, and the
objective denominator. The source and target conventions are supplied by the caller. -/
def problemBits (rows : List Ineq) (c : Objective) : ℕ :=
  natBits (columnCount rows c) + natBits rows.length +
    (rows.map fun row => coeffBits intBits row.coeffs + intBits row.bound).sum +
    coeffBits intBits c.coeffs + natBits c.denominator

end Size
end Silmaril.Logic.LinArith.Optimization
