module

public import Silmaril.Numeric.Approx.Constants.Unum.Defs
public import Silmaril.Numeric.Approx.Constants.Thms
public import Silmaril.Numeric.Unum.TypeII.Thms
public import Silmaril.Numeric.Unum.TypeIII.Thms
import Silmaril.Proofs.Numeric.Approx.Constants.Unum.Enclosure
import Silmaril.Proofs.Numeric.Approx.Constants.Unum.Rounding
import Silmaril.Proofs.Numeric.Approx.Constants.Unum.Nearest
import Silmaril.Proofs.Numeric.Approx.Constants.Unum.Formats

/-! # Certified unum enclosures, posit rounding and absolute nearest values -/

public section

namespace Silmaril.Numeric.Approx.Constants

open Silmaril.Numeric.Unum TypeIII

variable {i : Interval} {x : ℝ} {n : ℕ}

/-! ## Set-valued words -/

theorem Interval.Covered.not_point {α : Type*} [Enclosure α] {a : α} (h : i.Covered a) :
    ¬ IsPoint a :=
  Proofs.Numeric.Approx.Constants.Unum.not_point h

theorem Interval.covered_typeI {E : TypeI.Env} {w : TypeI.Word E} (ho : i.lo < i.hi)
    (h : i.fitsTypeI w) : i.Covered w :=
  ⟨ho, Proofs.Numeric.Approx.Constants.Unum.fitsI h⟩

theorem Interval.covered_typeII {c : TypeII.Cell ℚ} (ho : i.lo < i.hi) (h : i.fitsTypeII c) :
    i.Covered c :=
  ⟨ho, Proofs.Numeric.Approx.Constants.Unum.fitsII h⟩

/-- The two rational endpoint conversions alone also suffice if their words agree. -/
theorem Interval.typeI_agree {E : TypeI.Env} (ho : i.lo < i.hi)
    (he : TypeI.Word.ofRat E i.lo = TypeI.Word.ofRat E i.hi) :
    i.Covered (TypeI.Word.ofRat E i.lo) :=
  Proofs.Numeric.Approx.Constants.Unum.typeI_agree ho he

theorem Interval.typeII_agree {E : TypeII.Env ℚ n} (ho : i.lo < i.hi)
    (he : E.encode i.lo = E.encode i.hi) : i.Covered (E.decode (E.encode i.lo)) :=
  Proofs.Numeric.Approx.Constants.Unum.typeII_agree ho he

theorem Interval.typeI_spec {E : TypeI.Env} {w : TypeI.Word E} (h : i.typeI? E = some w) :
    i.Covered w :=
  Proofs.Numeric.Approx.Constants.Unum.typeI_spec h

theorem Interval.typeII_spec {E : TypeII.Env ℚ n} {w : TypeII.Word n}
    (h : i.typeII? E = some w) : i.Covered (E.decode w) :=
  Proofs.Numeric.Approx.Constants.Unum.typeII_spec h

theorem Interval.typeII_unique {E : TypeII.Env ℚ n} {w v : TypeII.Word n}
    (h : i.typeII? E = some w) (hx : i.Contains x) (hv : Value.finite x ∈ enclose (E.decode v)) :
    w = v := by
  have hw := (Interval.typeII_spec h).mem hx
  rw [← E.enclose_real] at hw hv
  exact (E.real.enclose_partition x).unique hw hv

theorem Constant.typeI_available (c : Constant) {E : TypeI.Env} (h : E ∈ typeIEnvs) :
    (c.bounds.typeI? E).isSome :=
  Proofs.Numeric.Approx.Constants.Unum.typeI_available c h

/-! ## Positive posit cells -/

theorem PositInterior.unique {p b : Posit n} (hp : PositInterior n p.bits.toNat x)
    (hb : PositInterior n b.bits.toNat x) : p = b :=
  Proofs.Numeric.Approx.Constants.Unum.unique hp hb

theorem PositInterior.roundRat {p : Posit n} {q : ℚ} (h : PositInterior n p.bits.toNat (q : ℝ)) :
    Posit.roundRat p.valid q = p :=
  (Proofs.Numeric.Approx.Constants.Unum.round_interior p.valid h).trans
    (Proofs.Numeric.Approx.Constants.Unum.word_bits p.valid p)

theorem Interval.posit?_eq_some_iff (h : 2 ≤ n) (p : Posit n) :
    i.posit? h = some p ↔ i.PositOK n p.bits.toNat :=
  Proofs.Numeric.Approx.Constants.Unum.posit_iff h p

theorem Interval.posit_spec (hx : i.Contains x) {h : 2 ≤ n} {p : Posit n}
    (hp : i.posit? h = some p) : PositCorrect i x p :=
  Proofs.Numeric.Approx.Constants.Unum.posit_spec hx hp

/-- This candidate need not coincide with the standard rounded word. -/
theorem Interval.posit_nearest (hx : i.Contains x) (p : Posit n)
    (h : i.PositBest n p.bits.toNat) : NearestValue x p (Posit.valueAt n false p.bits.toNat) :=
  Proofs.Numeric.Approx.Constants.Unum.posit_nearest hx p h

/-! ## Common posit widths -/

namespace Constant

variable (c : Constant) (n : ℕ)

theorem posit?_eq (hn : n ∈ positWidths) (h : 2 ≤ n) :
    c.bounds.posit? h = some (c.posit n hn) :=
  (Interval.posit?_eq_some_iff h _).mpr (Proofs.Numeric.Approx.Constants.Unum.posit_checks c n hn).1

theorem posit_spec (hn : n ∈ positWidths := by decide) : PositCorrect c.bounds c.real (c.posit n hn) :=
  Interval.posit_spec c.contains (c.posit?_eq n hn (c.posit n hn).valid)

theorem posit_nearest (hn : n ∈ positWidths := by decide) :
    NearestValue c.real (c.posit n hn) (Posit.valueAt n false (c.posit n hn).bits.toNat) :=
  Interval.posit_nearest c.contains _ (Proofs.Numeric.Approx.Constants.Unum.posit_checks c n hn).2.1

theorem posit_error (hn : n ∈ positWidths := by decide) :
    |(Posit.valueAt n false (c.posit n hn).bits.toNat : ℝ) - c.real| <
      (2 : ℝ) ^ (c.binade - ((n : ℤ) - 4)) := by
  refine (c.posit_spec n hn).error.trans_le ?_
  simpa using (Rat.cast_le (K := ℝ)).mpr (Proofs.Numeric.Approx.Constants.Unum.posit_checks c n hn).2.2

end Constant
end Silmaril.Numeric.Approx.Constants
