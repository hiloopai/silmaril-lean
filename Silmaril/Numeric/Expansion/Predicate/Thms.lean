module

public import Silmaril.Numeric.Expansion.Predicate.Defs
public import Silmaril.Numeric.Expansion.Filter.Thms
import Silmaril.Proofs.Numeric.Expansion.Predicate.Enclosure
import Silmaril.Proofs.Numeric.Expansion.Predicate.Correctness

/-! # Certified orientation and exact degeneracy for finite packed inputs -/

public section

namespace Silmaril.Numeric.Expansion.Predicate

open Silmaril.Numeric.Ieee754

variable {F : Std.Interchange}

theorem areaUnit_pos (a b c : Point F) : 0 < areaUnit a b c :=
  mul_pos (Filter.step_pos F _) (Filter.step_pos F _)

/-- A closed interval computed from the rounded coordinates alone. -/
theorem enclosure (a b c : Point F) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite) :
    |determinant a b c / areaUnit a b c - (estimate a b c).center| ≤
      (estimate a b c).radius :=
  Proofs.Numeric.Expansion.Predicate.enclosure a b c ha hb hc

/-- Uniform bounds across all interchange formats. The implementation uses Lean integers. -/
theorem estimate_bound (a b c : Point F) :
    |(estimate a b c).center| ≤ 2 ^ 61 ∧
    0 ≤ (estimate a b c).radius ∧ (estimate a b c).radius ≤ 2 ^ 32 + 2 :=
  Proofs.Numeric.Expansion.Predicate.estimate_bound a b c

theorem filter_sound (a b c : Point F) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite)
    {s : Ordering} (hs : (estimate a b c).sign? = some s) : s = orientation a b c :=
  Proofs.Numeric.Expansion.Predicate.filter_sound a b c ha hb hc hs

theorem gridDet_exact (a b c : Point F) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite) :
    determinant a b c = (gridDet a b c : ℚ) * Filter.step F 0 ^ 2 :=
  Proofs.Numeric.Expansion.Predicate.gridDet_exact a b c ha hb hc

/-- A finite format bounds even the fallback's full integer determinant. -/
theorem gridDet_bound (a b c : Point F) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite) :
    |gridDet a b c| < 2 ^ (2 * Filter.indexBits F + 3) :=
  Proofs.Numeric.Expansion.Predicate.gridDet_bound a b c ha hb hc

theorem gridSign_correct (a b c : Point F) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite) :
    gridSign a b c = orientation a b c :=
  Proofs.Numeric.Expansion.Predicate.gridSign_correct a b c ha hb hc

/-- Any two sound partial decisions can precede the exact fallback. -/
theorem orient2dUsing_spec {first refine : Refinement F} (hf : Sound first) (hr : Sound refine)
    (a b c : Point F) :
    (orient2dUsing first refine a b c).map Answer.sign =
      if a.Finite ∧ b.Finite ∧ c.Finite then some (orientation a b c) else none :=
  Proofs.Numeric.Expansion.Predicate.orient2dUsing_spec hf hr a b c

/-- A partial refinement needs only a proof about its successful decisions. -/
theorem orient2dWith_spec {refine : Refinement F} (hr : Sound refine) (a b c : Point F) :
    (orient2dWith refine a b c).map Answer.sign =
      if a.Finite ∧ b.Finite ∧ c.Finite then some (orientation a b c) else none :=
  orient2dUsing_spec (first := fun p q r => (estimate p q r).sign?)
    (fun p q r _ hp hq hr' hs => filter_sound p q r hp hq hr' hs) hr a b c

/-- Total contract. No range, separation, normality or non-degeneracy hypotheses. -/
theorem orient2d_spec (a b c : Point F) :
    (orient2d a b c).map Answer.sign =
      if a.Finite ∧ b.Finite ∧ c.Finite then some (orientation a b c) else none :=
  orient2dWith_spec (refine := fun _ _ _ => none) (by simp [Sound]) a b c

/-- The default predicate reports zero exactly on degeneracy and always via the fallback. -/
theorem collinear_iff (a b c : Point F) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite) :
    orient2d a b c = some ⟨.eq, .exact⟩ ↔ determinant a b c = 0 :=
  Proofs.Numeric.Expansion.Predicate.collinear_iff a b c ha hb hc

end Silmaril.Numeric.Expansion.Predicate
