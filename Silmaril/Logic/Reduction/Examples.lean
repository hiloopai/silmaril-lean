module

public import Silmaril.Logic.Reduction.Thms
public import Silmaril.Logic.SAT.LRAT.Thms

@[expose] public section

/-! The existing DIMACS CNF semantics and LRAT checker discharge a Boolean case
split, with a different refutation for each generated obligation. -/

namespace Silmaril.Logic.Reduction.Examples

open SAT

private def branch (F : CNF) (b : Bool) : CNF :=
  [if b then 2 else -2] :: F

private def splitOnTwo : SoundReduction CNF.Unsat CNF.Unsat :=
  SoundReduction.ofIndexed branch fun F branches τ => by
    have h := branches (τ 2) τ
    cases h₂ : τ 2 <;>
      simpa [branch, CNF.eval, Clause.eval, Lit.eval, Lit.var, Lit.pos, h₂] using h

example (F : CNF) :
    (∀ q ∈ splitOnTwo.obligations F, q.Unsat) ↔
      ∀ q ∈ [branch F false, branch F true], q.Unsat := by
  apply splitOnTwo.all_valid_iff_list
  intro q
  change (∃ b : Bool, branch F b = q) ↔ q ∈ _
  simp [Bool.exists_bool, eq_comm]

private def refutation (b : Bool) : List LRAT.Step :=
  [.add 6 [] (if b then [1, 4, 5] else [1, 2, 3])]

/-- Both branches must check. Supplying the positive branch's hints for the
negative branch fails against the formula that was actually generated. -/
example : LRAT.check (branch LRAT.fourClauses false) (refutation true) = false := by decide

theorem fourClauses_unsat : LRAT.fourClauses.Unsat := by
  apply splitOnTwo.certifyChecked (Evidence := fun _ => List LRAT.Step)
    { check := LRAT.check, sound := LRAT.check_sound }
  rintro _ ⟨b, rfl⟩
  exact ⟨refutation b, by cases b <;> decide⟩

end Silmaril.Logic.Reduction.Examples
