module

public import Silmaril.Numeric.Unum.TypeI.Literal.Defs
import Silmaril.Proofs.Numeric.Unum.TypeI.Literal.Values
import Silmaril.Numeric.Approx.Literal.Thms

/-! Lean applies the operand sign after unsigned scientific conversion. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeI.Literal

open Silmaril.Numeric Silmaril.Numeric.Unum.TypeI Word Approx

variable (E : Env) (l : Approx.Literal)

theorem notation_eq :
    (l.notationValue : Word E) = {ofRat E l.value with sign := l.neg} := by
  have hn : (ofRat E l.magnitude).kind ≠ .nan := by
    rcases ofRat_cases E l.magnitude with h | h | h <;> simp [h.1]
  have hs : (ofRat E l.magnitude).sign = false := by
    change decide (l.magnitude < 0) = false
    simp [not_lt.mpr l.magnitude_nonneg]
  change (if l.neg then -(ofRat E l.magnitude) else ofRat E l.magnitude) = _
  have same (s : Bool) :
      {ofRat E l.value with sign := s} = {ofRat E l.magnitude with sign := s} := by
    simp only [ofRat, l.abs_value, abs_of_nonneg l.magnitude_nonneg]
  rw [same]
  cases l.neg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hs]
  · change {ofRat E l.magnitude with
      sign := if (ofRat E l.magnitude).kind = Kind.nan then (ofRat E l.magnitude).sign
        else !(ofRat E l.magnitude).sign} = _
    simp [hn, hs]

theorem notation_contains : l.Contains (l.notationValue : Word E) := by
  have h := ofRat_mem E l.magnitude
  change Value.finite (l.magnitude : ℝ) ∈ enclose (ofRat E l.magnitude) at h
  change Value.finite (l.value : ℝ) ∈
    enclose (if l.neg then -(ofRat E l.magnitude) else ofRat E l.magnitude)
  unfold Approx.Literal.value Ieee754.Std.signed
  split
  · rw [Rat.cast_neg, mem_neg]
    exact h
  · exact h

end Silmaril.Proofs.Numeric.Unum.TypeI.Literal
