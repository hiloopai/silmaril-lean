module

public import Silmaril.Logic.Tableau.Propositional.Defs
import Silmaril.Proofs.Logic.Tableau.Propositional.Soundness

@[expose] public section

namespace Silmaril.Logic.Tableau.Propositional

open Silmaril.Logic.Institution.Examples.PL (Formula room)
open Silmaril.Logic.SAT.Institution (Literal)

variable {P : Type}

/-- Every expansion is invertible under the same valuation. -/
theorem Branch.next_iff (v : P → Prop) (b : Branch P) : b.next.Holds v ↔ b.Holds v :=
  Proofs.Logic.Tableau.Propositional.next_iff v b

/-- A saturated atomic branch is unsatisfiable exactly when a complementary pair occurs. -/
theorem hasClash_iff [DecidableEq P] (literals : List (Literal P)) :
    hasClash literals = true ↔ (∀ v, ¬ (Step.atomic literals).Holds v) :=
  Proofs.Logic.Tableau.Propositional.atomic_unsatisfiable_iff literals

theorem Certificate.check_sound [DecidableEq P] {b : Branch P} {c : Certificate}
    (h : c.check b = true) : b.Unsatisfiable :=
  Proofs.Logic.Tableau.Propositional.check_sound h

/-- Refuting true premises and a false conclusion is equivalent to institution entailment. -/
theorem Branch.unsatisfiable_ofEntailment_iff (Γ : List (Formula P)) (φ : Formula P) :
    (ofEntailment Γ φ).Unsatisfiable ↔ (room P).Entails {ψ | ψ ∈ Γ} φ :=
  Proofs.Logic.Tableau.Propositional.unsatisfiable_ofEntailment_iff Γ φ

/-- From a closed tableau, obtain entailment in the propositional institution. -/
theorem Certificate.check_entails [DecidableEq P] {Γ : List (Formula P)} {φ : Formula P}
    {c : Certificate} (h : c.check (Branch.ofEntailment Γ φ) = true) :
    (room P).Entails {ψ | ψ ∈ Γ} φ :=
  (Branch.unsatisfiable_ofEntailment_iff Γ φ).1 (check_sound h)

/-- Check validity by refuting the false assertion of a formula. -/
theorem Certificate.check_valid [DecidableEq P] {φ : Formula P} {c : Certificate}
    (h : c.check (Branch.ofEntailment [] φ) = true) : (room P).Entails ∅ φ :=
  fun M _ => check_entails h M (fun _ hmem => nomatch hmem)

end Silmaril.Logic.Tableau.Propositional
