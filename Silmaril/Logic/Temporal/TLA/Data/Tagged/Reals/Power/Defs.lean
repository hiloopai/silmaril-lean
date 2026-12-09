module

public import Mathlib.Basic.Real.Basic

/-! # The ProtoReals exponentiation predicate

*Specifying Systems* Fig. 18.5b defines `a ^ b` as `exp[a, b]`, where `exp`
is chosen from the functions on
`(RPos × Real) ∪ (Real × RPos) ∪ ((Real \ {0}) × Int)` satisfying four
conjuncts and a monotonicity condition. This module states that predicate
over Mathlib's `ℝ`, the carrier of `Value.real`, so its consequences for the
interpreted slice can be checked.

A function here is total. Every conjunct is quantified only over points of
the reference domain, except `mul`, whose right side may leave it. -/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged.ProtoReals

/-- The domain of `exp`: `RPos × Real`, `Real × RPos` and `(Real \ {0}) × Int`. -/
def PowDomain (a b : ℝ) : Prop :=
  0 < a ∨ 0 < b ∨ (a ≠ 0 ∧ ∃ n : ℤ, (n : ℝ) = b)

/-- The four conjuncts of the `exp` choice other than monotonicity. -/
structure PowAlgebra (f : ℝ → ℝ → ℝ) : Prop where
  /-- `∀ r ∈ Real : f[r, 1] = r`. -/
  one : ∀ r, f r 1 = r
  /-- `∀ r ∈ Real, m, n ∈ Int : r # 0 ⇒ f[r, m + n] = f[r, m] * f[r, n]`. -/
  add : ∀ r, r ≠ 0 → ∀ m n : ℤ, f r ((m : ℝ) + n) = f r m * f r n
  /-- `∀ r ∈ RPos : f[0, r] = 0`. -/
  zero : ∀ r, 0 < r → f 0 r = 0
  /-- `∀ r ∈ RPos, s, t ∈ Real : f[r, s * t] = f[f[r, s], t]`. -/
  mul : ∀ r, 0 < r → ∀ s t, f r (s * t) = f (f r s) t

/-- The monotonicity conjunct as printed:
`∀ r ∈ RPos, s, t ∈ RPos : s ≤ t ⇒ f[r, s] ≤ f[r, t]`. -/
def PowMonotone (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ r, 0 < r → ∀ s t, 0 < s → 0 < t → s ≤ t → f r s ≤ f r t

end Silmaril.Logic.Temporal.TLA.Data.Tagged.ProtoReals
