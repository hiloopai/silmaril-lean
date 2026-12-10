module

public import Silmaril.Numeric.Unum.TypeI.Literal.Defs
import Silmaril.Numeric.Unum.TypeI.Enclosure.Thms
import Silmaril.Proofs.Numeric.Unum.TypeI.Literal.Grid
import Silmaril.Proofs.Numeric.Unum.TypeI.Literal.Values
import Silmaril.Proofs.Numeric.Unum.TypeI.Literal.Notation

/-! # Certified maximum-width conversion and signed scientific literals -/

public section

namespace Silmaril.Numeric.Unum.TypeI

open Approx

theorem Env.coord_strictMono (E : Env) : StrictMono E.coord :=
  Proofs.Numeric.Unum.TypeI.Literal.coord_strictMono E

theorem Env.lower_spec (E : Env) {a : ℚ} (ha : 0 ≤ a) :
    E.lower a ≤ E.last ∧ E.coord (E.lower a) ≤ a ∧
      (E.lower a < E.last → a < E.coord (E.lower a + 1)) :=
  Proofs.Numeric.Unum.TypeI.Literal.lower_spec E ha

/-- The grid is exactly the set of magnitudes of valid maximum-width points,
with a positive sign for rational zero. -/
theorem Env.onGrid_iff (E : Env) (q : ℚ) :
    E.OnGrid q ↔ ∃ x : Word E, x.w = 2 ^ E.es ∧ x.t = 2 ^ E.fs ∧
      x.kind = .point ∧ x.sign = decide (q < 0) ∧ x.near.toRat = |q| :=
  Proofs.Numeric.Unum.TypeI.Literal.onGrid_iff E q

namespace Word

variable (E : Env) (q : ℚ)

theorem ofRat_layout :
    (ofRat E q).w = 2 ^ E.es ∧ (ofRat E q).t = 2 ^ E.fs ∧
      (ofRat E q).sign = decide (q < 0) := ⟨rfl, rfl, rfl⟩

/-- Total trichotomy. Rational inputs never produce NaN or exact infinity. -/
theorem ofRat_cases :
    let x := ofRat E q
    (x.kind = .point ∧ x.near.toRat = |q|) ∨
    (x.kind = .gap ∧ x.near.toRat < |q| ∧ |q| < x.far.toRat) ∨
    (x.kind = .ray ∧ x.near.toRat = E.coord E.last ∧ E.coord E.last < |q|) :=
  Proofs.Numeric.Unum.TypeI.Literal.ofRat_cases E q

theorem ofRat_ray_iff : (ofRat E q).kind = .ray ↔ E.coord E.last < |q| :=
  Proofs.Numeric.Unum.TypeI.Literal.ofRat_ray_iff E q

theorem ofRat_mem : toValue q ∈ enclose (ofRat E q) :=
  Proofs.Numeric.Unum.TypeI.Literal.ofRat_mem E q

theorem isPoint_ofRat : IsPoint (ofRat E q) ↔ E.OnGrid q :=
  Proofs.Numeric.Unum.TypeI.Literal.isPoint_ofRat E q

theorem ofRat_ubit : (ofRat E q).ubit = false ↔ E.OnGrid q := by
  rw [← Proofs.Numeric.Unum.TypeI.Literal.lower_exact]
  simp [ofRat]

private theorem singleton_iff {E : Env} {x : Word E} {v : Value} (h : v ∈ enclose x) :
    enclose x = {v} ↔ IsPoint x := by
  refine ⟨fun e => ⟨_, e⟩, fun ⟨w, e⟩ => ?_⟩
  rw [e, Set.mem_singleton_iff] at h
  rw [h, e]

theorem ofRat_singleton_iff : enclose (ofRat E q) = {toValue q} ↔ E.OnGrid q :=
  (singleton_iff (ofRat_mem E q)).trans (isPoint_ofRat E q)

theorem ofDecimal_mem (m e : ℤ) : toValue ((m : ℚ) * 10 ^ e) ∈ enclose (ofDecimal E m e) :=
  ofRat_mem E _

theorem ofScientific_eq (m : ℕ) (negExp : Bool) (e : ℕ) :
    (OfScientific.ofScientific m negExp e : Word E) =
      ofDecimal E m (if negExp then -(e : ℤ) else e) := rfl

variable {E} (x : Word E)

@[simp] theorem kind_neg : (-x).kind = x.kind := rfl

@[simp] theorem neg_neg : - -x = x :=
  Proofs.Numeric.Unum.TypeI.Literal.neg_neg x

theorem neg_nan (h : x.kind = .nan) : -x = x := by
  change {x with sign := if x.kind = .nan then x.sign else !x.sign} = x
  simp [h]

theorem mem_neg (r : ℝ) :
    Value.finite (-r) ∈ enclose (-x) ↔ Value.finite r ∈ enclose x :=
  Proofs.Numeric.Unum.TypeI.Literal.mem_neg x r

variable (E) (l : Approx.Literal)

/-- Signed notation agrees with rational conversion, retaining the operand sign even at zero. -/
theorem notation_eq :
    (l.notationValue : Word E) = {ofRat E l.value with sign := l.neg} :=
  Proofs.Numeric.Unum.TypeI.Literal.notation_eq E l

theorem notation_contains : l.Contains (l.notationValue : Word E) :=
  Proofs.Numeric.Unum.TypeI.Literal.notation_contains E l

theorem notation_ray_iff : (l.notationValue : Word E).kind = .ray ↔ E.coord E.last < |l.value| := by
  rw [notation_eq]
  exact ofRat_ray_iff E l.value

theorem isPoint_notation : IsPoint (l.notationValue : Word E) ↔ E.OnGrid l.value := by
  rw [notation_eq, isPoint_iff]
  exact (isPoint_iff (ofRat E l.value)).symm.trans (isPoint_ofRat E l.value)

theorem notation_singleton_iff :
    enclose (l.notationValue : Word E) = {toValue l.value} ↔ E.OnGrid l.value :=
  (singleton_iff (notation_contains E l)).trans (isPoint_notation E l)

end Word
end Silmaril.Numeric.Unum.TypeI
