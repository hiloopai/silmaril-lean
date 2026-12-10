module

public import Silmaril.Numeric.Unum.TypeI.Literal.Defs
import Silmaril.Proofs.Numeric.Unum.TypeI.Literal.Grid
import Silmaril.Numeric.Unum.TypeI.Enclosure.Thms
import Silmaril.Numeric.Approx.Core.Thms

/-! Membership, singleton criterion and overflow for finite rational input. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeI.Literal

open Silmaril.Numeric.Unum.TypeI Silmaril.Numeric.Approx Word

variable (E : Env) (q : ℚ)

theorem ofRat_cases :
    let x := ofRat E q
    (x.kind = .point ∧ x.near.toRat = |q|) ∨
    (x.kind = .gap ∧ x.near.toRat < |q| ∧ |q| < x.far.toRat) ∨
    (x.kind = .ray ∧ x.near.toRat = E.coord E.last ∧ E.coord E.last < |q|) := by
  obtain ⟨hn, hf, hk⟩ := ofRat_fields E q
  obtain ⟨hl, ha, hb⟩ := lower_spec E (abs_nonneg q)
  dsimp only
  rw [hn, hf, hk]
  split
  · exact .inl ⟨rfl, ‹_›⟩
  · rename_i h
    have lt := lt_of_le_of_ne ha h
    split
    · rename_i he
      exact .inr (.inr ⟨rfl, congrArg E.coord he, he ▸ lt⟩)
    · exact .inr (.inl ⟨rfl, lt, hb (lt_of_le_of_ne hl ‹_›)⟩)

theorem isPoint_ofRat : IsPoint (ofRat E q) ↔ E.OnGrid q := by
  rw [isPoint_iff, (ofRat_fields E q).2.2, ← lower_exact]
  split_ifs <;> simp_all

theorem ofRat_ray_iff : (ofRat E q).kind = .ray ↔ E.coord E.last < |q| := by
  constructor
  · intro h
    rcases ofRat_cases E q with h' | h' | h' <;> simp_all
  · intro h
    rw [(ofRat_fields E q).2.2]
    simp only [Env.lower, h.le, h.ne, ↓reduceIte]

theorem ofRat_mem : toValue q ∈ enclose (ofRat E q) := by
  have hs : (ofRat E q).sign = decide (q < 0) := rfl
  rcases ofRat_cases E q with ⟨h, hn⟩ | ⟨h, hn, hf⟩ | ⟨h, hn, hl⟩
  · rw [enclose_point _ h, hs, hn]
    by_cases neg : q < 0
    · simp [neg, abs_of_neg neg]
    · simp [neg, abs_of_nonneg (le_of_not_gt neg)]
  · rw [enclose_gap _ h, hs]
    refine ⟨(q : ℝ), ?_, rfl⟩
    by_cases neg : q < 0
    · rw [abs_of_neg neg] at hn hf
      simp only [neg, decide_true, ↓reduceIte, Set.mem_Ioo, Dyadic.toReal,
        ← Rat.cast_neg, Rat.cast_lt]
      exact ⟨neg_lt.mp hf, lt_neg.mp hn⟩
    · rw [abs_of_nonneg (le_of_not_gt neg)] at hn hf
      simp [neg, Dyadic.toReal, hn, hf]
  · rw [enclose_ray _ h, hs]
    refine ⟨(q : ℝ), ?_, rfl⟩
    by_cases neg : q < 0
    · rw [abs_of_neg neg] at hl
      simp only [neg, decide_true, ↓reduceIte, Set.mem_Iio, Dyadic.toReal, hn,
        ← Rat.cast_neg, Rat.cast_lt]
      exact lt_neg.mp hl
    · rw [abs_of_nonneg (le_of_not_gt neg)] at hl
      simp [neg, Dyadic.toReal, hn, hl]

theorem neg_neg {E : Env} (x : Word E) : - -x = x := by
  change {x with sign := if x.kind = .nan then (-x).sign else !(-x).sign} = x
  change {x with sign := if x.kind = .nan then
    (if x.kind = .nan then x.sign else !x.sign) else
    !(if x.kind = .nan then x.sign else !x.sign)} = x
  split <;> simp

theorem mem_neg {E : Env} (x : Word E) (r : ℝ) :
    Value.finite (-r) ∈ enclose (-x) ↔ Value.finite r ∈ enclose x := by
  have hk : (-x).kind = x.kind := rfl
  have hn : (-x).near = x.near := rfl
  have hf : (-x).far = x.far := rfl
  have hs : (-x).sign = if x.kind = .nan then x.sign else !x.sign := rfl
  change _ ∈ (-x).observations ↔ _ ∈ x.observations
  rw [observations, observations, hk]
  cases h : x.kind <;> cases s : x.sign <;>
    simp [hs, hn, hf, h, s, toValue_of_real, Value.posInf, Value.negInf, Value.finite,
      and_comm]
  · exact neg_eq_iff_eq_neg
  · exact and_congr neg_lt lt_neg
  · exact lt_neg
  all_goals constructor <;> intro h <;> cases h

end Silmaril.Proofs.Numeric.Unum.TypeI.Literal
