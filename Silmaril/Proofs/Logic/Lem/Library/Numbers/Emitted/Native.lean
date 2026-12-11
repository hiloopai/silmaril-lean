module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Defs
import Silmaril.Logic.Lem.Shallow.Notation

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Proofs

open Core Native
open scoped Shallow
variable (c : Claim) (z : Rat)

theorem rhs : c.rhs c.input = c.input := by
  cases c
  · rfl
  · change (2 : Rat) = Rat.divInt 8 4
    rw [Rat.divInt_eq_div]
    norm_num

theorem intended : c.test z Rat.num denominator = true := by
  simp only [Claim.test, rhs, denominator, decide_eq_true_eq]
  exact Rational.reconstruct Standard.holNumbers z c.input

theorem criterion (a b : Rat → Int) :
    c.test z a b = true ↔
      if b c.input = 0 then (a c.input : Rat) * z = c.input
      else (a c.input : Rat) = c.input * (b c.input : Rat) := by
  simp only [Claim.test, rhs, decide_eq_true_eq]
  split
  next hz =>
    rw [hz]
    exact iff_of_eq (congrArg (· = c.input) (Rational.hol_zero _ _ z _))
  next nz =>
    exact Rational.divide_iff Standard.holNumbers z _ _ _ (Int.cast_ne_zero.mpr nz)

theorem counterexample : c.test z (fun _ => 0) (fun _ => 1) = false := by
  simp only [Claim.test, rhs, decide_eq_false_iff_not]
  change Rational.divide Standard.holNumbers z 0 1 ≠ _
  rw [Rational.divide_nonzero Standard.holNumbers z 0 1 one_ne_zero, zero_div]
  cases c <;> norm_num [Claim.input, Claim.n, Rat.divInt_eq_div]

theorem signed_eq (isa : Bool) {d} {Γ : Ctx 0 d} (ρ : @Env _ _ D Fin.elim0 Γ) :
    letI := D
    (signed isa c).eval (model isa z) Fin.elim0 ρ = c.n := by
  cases isa <;> cases c <;> rfl

private theorem input_eq : Rational.holCons z c.n 4 = c.input := by
  have h := (Rational.hol_fraction_iff (fun _ => 0) id z c.n 4).mpr (.inl (by decide))
  rw [← h, Rational.divide_nonzero (.hol _ _) _ _ _ (show Rat.ofInt 4 ≠ 0 by decide)]
  exact (Rat.divInt_eq_div _ _).symm

private def application (c : Claim) (z x : Rat) (a b : Rat → Int) :=
  decide (Rational.divide Standard.holNumbers z (Rat.ofInt (a x)) (Rat.ofInt (b x)) = c.rhs x)

theorem raw_eq :
    letI := D
    (raw c).value (model false z) Fin.elim0 = c.test z := by
  calc
    _ = application c z (Rational.holCons z c.n 4) := by cases c <;> lem_rfl
    _ = _ := congrArg (application c z) (input_eq c z)

theorem closed_eq (isa : Bool) :
    letI := D
    (closed isa c).value (model isa z) Fin.elim0 = true := by
  cases isa
  · let _ := D
    have e : (closed false c).value (model false z) Fin.elim0 =
        application c z (Rational.holCons z c.n 4) Rat.num denominator := by cases c <;> lem_rfl
    exact e.trans ((congrArg (fun x => application c z x Rat.num denominator) (input_eq c z)).trans
      (intended c z))
  · have h := Rational.reconstruct .isabelle () c.input
    have he : Rat.divInt c.input.num 1 / Rat.divInt (denominator c.input) 1 = c.rhs c.input := by
      rw [rhs, Rat.divInt_eq_div, Rat.divInt_eq_div, Int.cast_one, div_one, div_one]
      exact h
    calc
      _ = decide (Rat.divInt c.input.num 1 / Rat.divInt (denominator c.input) 1 = c.rhs c.input) := by
        cases c <;> lem_rfl
      _ = _ := decide_eq_true he

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Proofs
