module

public import Silmaril.ProofFormats.ProblemRepresentation.Dasl.Numeric.Thms
import Silmaril.Logic.Concrete.SExp.Thms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Std.Data.String.ToInt
import Std.Data.String.ToNat
-- Unfold numeral parsing in the kernel checks of literal DASL values.
import all Init.Data.List.SplitOn.Basic
import all Init.Data.Int.Repr
import all Init.Data.Repr
import all Init.Data.Nat.ToString

@[expose] public section

namespace Silmaril.ProofFormats.ProblemRepresentation.Dasl.Numeric.Examples

open Silmaril.Formats.Dasl
open Silmaril.Logic.LinArith
open Optimization (Minimization)
open Silmaril.ProofFormats.DaslSyntax (inlineAll linkAll)

/-- Minimize `3x/2` subject to `-x/3 - x/3 ≤ -1/3`. -/
def fractional : Problem :=
  ⟨[⟨⟨[(0, -1), (0, -1)], -1⟩, 3, by decide⟩], ⟨[(0, 3)], 2, by decide⟩⟩

def fractionalValue (domain : Domain) : Value :=
  let list := Encode.list.encode
  let minusThird := list [.string "0", .string "-1"]
  list [.string domain.tag, list [.string "min", .string "2", list [.string "0", .string "3"]],
    list [.string "le", .string "3", .string "-1", minusThird, minusThird]]

theorem fractional_read (domain : Domain) : read? domain (fractionalValue domain) = some fractional := by
  have layout : fractionalValue domain = write domain inlineAll fractional := rfl
  rw [layout, read_write]

theorem fractional_decodes (domain : Domain) :
    decodeMinimization? domain (fractionalValue domain) = some (domain.minimization fractional) :=
  decodeMinimization_of_read domain (fractional_read domain)

theorem linked_lp : (per .lp).rel (fractionalValue .lp) (write .lp linkAll fractional) :=
  ⟨fractional, fractional_read .lp, read_write .lp linkAll fractional⟩

def point {K : Type} [Zero K] (x : K) : ℕ → K
  | 0 => x
  | _ + 1 => 0

private theorem lp_sat (x : ℕ → ℚ) :
    (Domain.lp.minimization fractional).satisfies x ↔ (1/2 : ℚ) ≤ x 0 := by
  change (∀ row ∈ fractional.toSource.rows, row.Sat x) ↔ _
  simp [fractional, Problem.toSource, Ineq.Sat, Ineq.eval]
  constructor <;> intro h <;> linarith

private theorem ilp_sat (x : Integer.Assignment) :
    (Domain.ilp.minimization fractional).satisfies x ↔ 1 ≤ x 0 := by
  change (∀ row ∈ fractional.toSource.rows, row.Sat x) ↔ _
  simp [fractional, Problem.toSource, Ineq.Sat, Ineq.eval]
  omega

theorem fractional_lp_min :
    (Domain.lp.minimization fractional).IsMin (point (1/2 : ℚ)) := by
  refine ⟨(lp_sat _).mpr le_rfl, fun y hy => ?_⟩
  have bound := (lp_sat y).mp hy
  simp [Domain.minimization, fractional, Problem.toSource, Optimization.Problem.lp,
    Optimization.Objective.eval, Ineq.eval, point]
  linarith

theorem fractional_ilp_min :
    (Domain.ilp.minimization fractional).IsMin (point (1 : ℤ)) := by
  refine ⟨(ilp_sat _).mpr le_rfl, fun y hy => ?_⟩
  have bound : (1 : ℚ) ≤ (y 0 : ℚ) := by exact_mod_cast (ilp_sat y).mp hy
  simp [Domain.minimization, fractional, Problem.toSource, Optimization.Problem.ilp,
    Optimization.Objective.eval, Ineq.eval, Integer.Assignment.toRat, point]
  linarith

theorem fractional_standard_lp :
    let t := Domain.lp.translation fractional
    (Domain.lp.standard fractional.toSource.toStandard).IsMin (t.lift (point (1/2 : ℚ))) ∧
      (Domain.lp.standard fractional.toSource.toStandard).value (t.lift (point (1/2 : ℚ))) = 3/4 := by
  exact ⟨(Minimization.Translation.lift_min_iff _ fractional_lp_min.1).mpr fractional_lp_min,
    (Domain.lp.translation fractional).lift_value _ |>.trans (by decide +kernel)⟩

theorem fractional_standard_ilp :
    let t := Domain.ilp.translation fractional
    (Domain.ilp.standard fractional.toSource.toStandard).IsMin (t.lift (point (1 : ℤ))) ∧
      (Domain.ilp.standard fractional.toSource.toStandard).value (t.lift (point (1 : ℤ))) = 3/2 := by
  exact ⟨(Minimization.Translation.lift_min_iff _ fractional_ilp_min.1).mpr fractional_ilp_min,
    (Domain.ilp.translation fractional).lift_value _ |>.trans (by decide +kernel)⟩

theorem rejects_wrong_domain :
    read? .ilp (fractionalValue .lp) = none ∧ read? .lp (fractionalValue .ilp) = none := by
  exact ⟨rfl, rfl⟩

theorem rejects_malformed_layout :
    read? .lp (.string "lp") = none ∧
    read? .lp (Encode.list.encode [.string "lp"]) = none ∧
    read? .lp (Encode.list.encode [.string "lp", Encode.list.encode [.string "max", .string "1"]]) =
      none ∧
    read? .lp (Encode.list.encode [.string "lp", Encode.list.encode [.string "min", .i64 1]]) =
      none ∧
    readEntry? (.list [.atom "0", .atom "1", .atom "2"]) = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem rejects_malformed_numerals :
    readRow? (.list [.atom "le", .atom "0", .atom "1"]) = none ∧
    readObjective? (.list [.atom "min", .atom "-1"]) = none ∧
    readEntry? (.list [.atom "-1", .atom "1"]) = none ∧
    readEntry? (.list [.atom "01", .atom "1"]) = none ∧
    readEntry? (.list [.atom "1", .atom "-0"]) = none ∧
    readRow? (.list [.atom "le", .atom "1", .atom "1/2"]) = none := by
  have negative : "-1".toNat? = none := by
    rw [String.toNat?_eq_none_iff, ← Bool.not_eq_true, String.isNat_iff]
    simp
  have leading : "01".toNat? = some 1 := by
    rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit (by decide) (by simp))]
    decide +kernel
  have malformed : "1/2".toInt? = none := by
    rw [String.toInt?_eq_none_iff, ← Bool.not_eq_true, String.isInt_iff]
    rintro (h | ⟨tail, h, _⟩)
    · simp [String.isNat_iff] at h
    · simpa using congrArg String.toList h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change readRow? (.list [.atom "le", Logic.Concrete.SExp.num 0, .atom "1"]) = none
    simp [readRow?]
  · simp [readObjective?, Logic.Concrete.SExp.num?, negative]
  · simp [readEntry?, Logic.Concrete.SExp.num?, negative]
  · have noncanonical : Nat.repr 1 ≠ "01" := by decide +kernel
    simp [readEntry?, Logic.Concrete.SExp.num?, leading, noncanonical]
  · change readEntry? (.list [Logic.Concrete.SExp.num 1, .atom ("-" ++ Nat.repr 0)]) = none
    simp [readEntry?, readSigned?]
    decide +kernel
  · change readRow? (.list [.atom "le", Logic.Concrete.SExp.num 1, .atom "1/2"]) = none
    simp [readRow?, readSigned?, malformed]

theorem unbounded_keys_and_coefficients :
    readEntry? (.list [.atom "18446744073709551616", .atom "-18446744073709551617"]) =
      some (18446744073709551616, -18446744073709551617) := by
  change readEntry? (entryForm (18446744073709551616, -18446744073709551617)) = _
  simp [readEntry?, entryForm, readSigned?, signed]

theorem empty_and_zero_entries :
    read? .lp (Encode.list.encode [.string "lp", Encode.list.encode [.string "min", .string "1"]]) =
      some ⟨[], ⟨[], 1, Nat.zero_lt_one⟩⟩ ∧
    readEntry? (.list [.atom "0", .atom "0"]) = some (0, 0) := by
  constructor
  · change read? .lp (write .lp inlineAll ⟨[], ⟨[], 1, Nat.zero_lt_one⟩⟩) = _
    exact read_write _ _ _
  · change readEntry? (entryForm (0, 0)) = _
    simp [readEntry?, entryForm, readSigned?, signed]

end Silmaril.ProofFormats.ProblemRepresentation.Dasl.Numeric.Examples
