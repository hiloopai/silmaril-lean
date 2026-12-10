module

public import Silmaril.Numeric.Expansion.Filter.Defs
import Silmaril.Proofs.Numeric.Expansion.Filter.Grid

/-! # Exact and rounded coordinates from IEEE interchange fields -/

public section

namespace Silmaril.Numeric.Expansion.Filter

open Silmaril.Numeric.Ieee754

variable {F : Std.Interchange}

theorem finite_iff (x : Binary F) :
    Finite x ↔ ∃ s m, x.datum = .fin s m :=
  Proofs.Numeric.Expansion.Filter.finite_iff x

theorem step_pos (F : Std.Interchange) (d : ℕ) : 0 < step F d := by
  unfold step
  positivity

/-- Exact reconstruction, including both zeros and the full subnormal range. -/
theorem value_index (x : Binary F) (hx : Finite x) :
    value x = (index x : ℚ) * step F 0 :=
  Proofs.Numeric.Expansion.Filter.value_index x hx

theorem index_bound (x : Binary F) (hx : Finite x) :
    |index x| < 2 ^ indexBits F :=
  Proofs.Numeric.Expansion.Filter.index_bound x hx

/-- Error in units of the common grid, independent of the exponent gap. -/
theorem rounded_error (x : Binary F) (hx : Finite x) {d : ℕ} (hd : shift x ≤ d) :
    |(rounded x d : ℚ) - value x / step F d| ≤ 1 / 2 :=
  Proofs.Numeric.Expansion.Filter.rounded_error x hx hd

/-- The scale chosen by `axisShift` satisfies this lower bound for each coordinate. -/
theorem rounded_bound (x : Binary F) {d : ℕ} (hd : shift x + (F.t + 1 - 29) ≤ d) :
    |rounded x d| ≤ 2 ^ 29 :=
  Proofs.Numeric.Expansion.Filter.rounded_bound x hd

end Silmaril.Numeric.Expansion.Filter
