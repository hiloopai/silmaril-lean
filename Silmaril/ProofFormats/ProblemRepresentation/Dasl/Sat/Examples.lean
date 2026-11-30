module

public import Silmaril.ProofFormats.ProblemRepresentation.Dasl.Sat.Thms
import Std.Data.String.ToInt
import Std.Data.String.ToNat
-- Expose the splitter and numeral operations for kernel reduction of concrete fixtures.
import all Init.Data.List.SplitOn.Basic
import all Init.Data.Int.Repr
import all Init.Data.Repr
import all Init.Data.Nat.ToString

@[expose] public section

namespace Silmaril.ProofFormats.ProblemRepresentation.Dasl.Sat.Examples

open Silmaril.Formats.Dasl
open Silmaril.Logic.SAT (CNF)
open Silmaril.ProofFormats.DaslSyntax (inlineAll linkAll)

def sample : CNF := [[1], [-1], [2, -12, 2]]

def text : String := "c contradictory units and a repeated literal\np cnf 12 3\n1 0\n-1 0\n2 -12 2 0\n"

def inlineValue : Value :=
  Encode.list.encode [.string "cnf", Encode.list.encode [.string "1"],
    Encode.list.encode [.string "-1"], Encode.list.encode [.string "2", .string "-12", .string "2"]]

def linkedValue : Value :=
  let linkedClause := fun tokens : List Value => Value.obj (Encode.list.encode (tokens.map Value.obj))
  Encode.list.encode [.string "cnf", linkedClause [.string "1"], linkedClause [.string "-1"],
    linkedClause [.string "2", .string "-12", .string "2"]]

theorem text_decodes : Dimacs.parse? text = some sample := by decide +kernel

theorem inline_is_write : inlineValue = write inlineAll sample := by rfl

theorem linked_is_write : linkedValue = write linkAll sample := by rfl

theorem inline_and_linked_match_text :
    per.rel (.inl inlineValue) (.inr text) ∧ per.rel (.inl linkedValue) (.inr text) :=
  ⟨inline_is_write ▸ write_dimacs_equiv inlineAll text_decodes,
   linked_is_write ▸ write_dimacs_equiv linkAll text_decodes⟩

/-- The ordered database retains the unit clauses at positions 1 and 2, so
the same trace can add the empty clause from either representation. -/
theorem linked_lrat :
    checkLrat (.inl linkedValue) [.add 4 [] [1, 2]] = true := by
  rw [checkLrat_eq inline_and_linked_match_text.2]
  change (Dimacs.parse? text).any _ = true
  rw [text_decodes]
  decide +kernel

theorem empty_cases :
    read? (write inlineAll []) = some [] ∧ read? (write inlineAll [[]]) = some [[]] := by
  exact ⟨read_write inlineAll (by simp [ZeroFree]), read_write inlineAll (by simp [ZeroFree])⟩

theorem rejects_malformed :
    readLit? (.atom "0") = none ∧ readLit? (.atom "-0") = none ∧
    readLit? (.atom "01") = none ∧ readLit? (.atom "1_2") = none ∧
    readLit? (.atom "1x") = none := by
  have leading : "01".toNat? = some 1 := by
    rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit (by decide) (by simp))]
    decide +kernel
  have separated : "1_2".toNat? = some 12 := by
    have isNat : "1_2".isNat = true := by rw [String.isNat_iff]; decide +kernel
    rw [String.toNat?_eq_some_ofDigitChars isNat]
    decide +kernel
  have malformed : "1x".toInt? = none := by
    rw [String.toInt?_eq_none_iff, ← Bool.not_eq_true, String.isInt_iff]
    rintro (h | ⟨tail, h, _⟩)
    · simp [String.isNat_iff] at h
    · simpa using congrArg String.toList h
  refine ⟨?_, ?_, ?_, ?_, by simp [readLit?, malformed]⟩
  · change readLit? (.atom (Int.repr 0)) = none
    simp [readLit?]
  · change readLit? (.atom ("-" ++ Nat.repr 0)) = none
    simp [readLit?]
  · rw [readLit?, String.toInt?_eq_some_of_toNat?_eq_some leading]
    decide +kernel
  · rw [readLit?, String.toInt?_eq_some_of_toNat?_eq_some separated]
    decide +kernel

theorem rejects_embedded_zero : read? (write linkAll [[1, 0]]) = none := by
  have repr (n : Int) : readLit? (.atom n.repr) = if n ≠ 0 then some n else none := by simp [readLit?]
  simp [read?, write, DaslSyntax.read_render, readForm?, formulaForm, DaslSyntax.taggedList,
    readClause?, clauseForm, repr]

end Silmaril.ProofFormats.ProblemRepresentation.Dasl.Sat.Examples
