module

public import Silmaril.Numeric.Unum.TypeII.Defs
import Silmaril.Numeric.Approx.Core.Thms

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeII

open Silmaril.Numeric.Unum.TypeII Silmaril.Numeric.Approx

variable {n : Nat} (E : Env ℚ n)

private theorem magnitude_real (i : Fin (quarter n)) :
    E.real.magnitude i = (E.magnitude i : ℝ) := by
  unfold Env.magnitude
  split_ifs <;> simp [Env.real]

private theorem knot_real (i : Index n) : E.real.knot i = (E.knot i : ℝ) := by
  unfold Env.knot
  split_ifs <;> simp [magnitude_real]

theorem decode_real (w : Word n) : E.real.decode w = (E.decode w).real := by
  unfold Env.decode Env.atRank
  split_ifs <;> simp [Cell.real, knot_real]

theorem real_contains (c : Cell ℚ) (x : Option ℚ) :
    c.real.contains (x.map toReal) ↔ c.contains x := by
  cases c <;> cases x <;> simp [Cell.real, Cell.contains]

theorem enclose_point (x : ℝ) : enclose (Cell.point x) = {Value.finite x} := by
  ext v
  rcases v with (_ | (_ | y)) | _
  · exact iff_of_false id (by intro h; cases h)
  · exact iff_of_false id (by intro h; cases h)
  · exact Value.finite_inj.symm
  · exact iff_of_false id (by intro h; cases h)

theorem enclose_infinity : enclose (Cell.infinity : Cell ℝ) = {Value.negInf, Value.posInf} := by
  ext v
  rcases v with (_ | (_ | y)) | _
  · exact iff_of_true trivial (Or.inl rfl)
  · exact iff_of_true trivial (Or.inr rfl)
  · exact iff_of_false id (by rintro (h | h) <;> cases h)
  · exact iff_of_false id (by rintro (h | h) <;> cases h)

/-- A singleton pullback forces any two finite members to agree. -/
private theorem eq_of_point {c : Cell ℝ} (h : IsPoint c) {x y : ℝ}
    (hx : c.contains (some x)) (hy : c.contains (some y)) : x = y :=
  Value.finite_inj.mp (((mem_enclose_iff c h (.finite x)).mp hx).trans
    ((mem_enclose_iff c h (.finite y)).mp hy).symm)

theorem isPoint_iff (c : Cell ℝ) (hc : ∃ x, c.contains x) :
    IsPoint c ↔ ∃ x, c = .point x := by
  constructor
  · intro h
    cases c with
    | point a => exact ⟨a, rfl⟩
    | infinity =>
      have ha := (mem_enclose_iff _ h .negInf).mp trivial
      have hb := (mem_enclose_iff _ h .posInf).mp trivial
      cases ha.trans hb.symm
    | below b =>
      obtain ⟨x, hx⟩ := exists_lt b
      obtain ⟨y, hy⟩ := exists_lt x
      exact (hy.ne (eq_of_point h (hy.trans hx) hx)).elim
    | above a =>
      obtain ⟨x, hx⟩ := exists_gt a
      obtain ⟨y, hy⟩ := exists_gt x
      exact (hy.ne (eq_of_point h hx (hx.trans hy))).elim
    | between a b =>
      obtain ⟨_ | x, hx⟩ := hc
      · exact hx.elim
      obtain ⟨y, hy, hy'⟩ := exists_between hx.2
      exact (hy.ne (eq_of_point h hx ⟨hx.1.trans hy, hy'⟩)).elim
  · rintro ⟨x, rfl⟩
    exact ⟨.finite x, enclose_point x⟩

end Silmaril.Proofs.Numeric.Unum.TypeII
