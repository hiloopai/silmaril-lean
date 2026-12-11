module

public import Silmaril.Numeric.Expansion.Integration.Geometry.Binary64.Defs
public import Silmaril.Numeric.Expansion.Integration.Geometry.Thms
import Silmaril.Proofs.Numeric.Expansion.Integration.Geometry.Binary64.Correctness

/-! # Unconditional adaptive signs for binary64 -/

public section

namespace Silmaril.Numeric.Expansion.Geometry

theorem backend64_lawful (mode : Products) : (backend64 mode).Lawful Integration.Packed.bands :=
  Proofs.Numeric.Expansion.Geometry.backend64_lawful mode

theorem refine64_sound (mode : Products) (q : Packed .binary64) (hq : Finite q) {s : Ordering}
    (hs : refine64? mode q = some s) : s = sign (determinant q) :=
  Proofs.Numeric.Expansion.Geometry.refine64_sound mode q hq hs

/-- All encodings and both product modes, with no exponent, separation or backend premises. -/
theorem decide64_spec (q : Packed .binary64) (mode : Products) :
    (decide64 q mode).map Predicate.Answer.sign =
      if Finite q then some (sign (signedDet (q.map Filter.value))) else none := by
  rw [← polynomial_eq_det]
  exact decideWith_spec _ q (fun hq _ hs => refine64_sound mode q hq hs)

/-- The modes may take different paths but always agree with the two-stage decision. -/
theorem decide64_sign (q : Packed .binary64) (mode : Products) :
    (decide64 q mode).map Predicate.Answer.sign = (decideGrid q).map Predicate.Answer.sign :=
  (decide64_spec q mode).trans (decideGrid_spec q).symm

theorem decide64_exact_iff (q : Packed .binary64) (mode : Products) :
    (decide64 q mode).map Predicate.Answer.path = some .exact ↔
      Finite q ∧ (estimate q).sign? = none ∧ expansion? (backend64 mode) q = none :=
  Proofs.Numeric.Expansion.Geometry.decide64_exact_iff q mode

end Silmaril.Numeric.Expansion.Geometry
