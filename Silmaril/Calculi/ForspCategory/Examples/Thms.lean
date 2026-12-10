module

public import Silmaril.Calculi.ForspCategory.Examples.Defs
import Silmaril.Proofs.Calculi.ForspCategory.Examples

/-! # Quotations, branching executions and limits of projected equality -/

public section
namespace Silmaril.Calculi.ForspCategory.Examples

open Forsp CategoryTheory

/-- Quoting literal data and writing it directly give distinct instruction
streams but equal arrows modulo validity, even after a change of alphabet. -/
theorem quote_literal (A : Signature) (d : A.D) :
    Valid (.eq (Program.quote (.data d)) (literal A d)) :=
  Proofs.quote_literal A d

example (A : Signature) (d : A.D) :
    (projectValid A).map (Program.quote (.data d)).arrow = (projectValid A).map (literal A d).arrow :=
  (projectValid_eq_iff _ _).mpr (quote_literal A d)

example {A B : Signature} (σ : A ⟶ B) (d : A.D) :
    Valid (.eq (rename σ (Program.quote (.data d))) (rename σ (literal A d))) :=
  Valid.translate σ (quote_literal A d)

/-- A pending quote faults alone but consumes the next symbol if concatenated. -/
example : ¬ Balanced false ([.sym false] : List (Obj Bool Nat Bool)) := by
  intro h
  cases h with | word h _ => exact h rfl

example : Runs rules Replies 1 ⟨.code (.list [.sym false]), initial, []⟩
    (.error .missingQuote initial) := .error .missingQuote

example : Runs rules Replies 2 ⟨.code (.list ([.sym false] ++ [.sym false])), initial, []⟩
    (.done { initial with stack := [.sym false] }) := .step .quote (.done .done)

/-- Dynamic computation calls a closure and returns across both frames
before the suffix pushes the reserved symbol as data. -/
theorem computed : Runs rules Replies 9 ((invoke.seq suffix).start initial) (.done finalState) :=
  Proofs.computed

theorem failed : Runs rules Replies 2 ((invoke.seq suffix).start initial) (.error .underflow changed) :=
  .step (.resolve (by decide) rfl) (.error (.fail .fail))

theorem diverges : Diverges rules Replies ((invoke.seq suffix).start initial) :=
  Proofs.diverges

theorem may_block :
    ∃ c, Runs rules Replies 2 ((invoke.seq suffix).start initial) (.more c) ∧
      Stuck rules Replies c :=
  Proofs.may_block

example : (Except.ok initial, Except.error (.underflow, changed)) ∈
    ((semantics rules Replies).map invoke.arrow ≫ (semantics rules Replies).map suffix.arrow).rel := by
  rw [← Functor.map_comp]
  exact (semantics_iff_runs rules Replies (invoke.seq suffix) _ _).mpr ⟨2, failed⟩

example : (Except.ok initial, Except.ok finalState) ∈
    ((semantics rules Replies).map invoke.arrow ≫ (semantics rules Replies).map suffix.arrow).rel := by
  rw [← Functor.map_comp]
  exact (semantics_iff_runs rules Replies (invoke.seq suffix) _ _).mpr ⟨9, computed⟩

/-- A successful-return convention can identify empty and double pushes
while distinguishing them after a common suffix. -/
theorem projected_not_congruence :
    projected.Sat (.eq Program.skip (suffix.seq suffix)) ∧
      ¬ projected.Sat (.eq (Program.skip.seq suffix) ((suffix.seq suffix).seq suffix)) :=
  Proofs.projected_not_congruence

end Silmaril.Calculi.ForspCategory.Examples
