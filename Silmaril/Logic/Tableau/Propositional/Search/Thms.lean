module

public import Silmaril.Logic.Tableau.Propositional.Search.Defs
public import Silmaril.Logic.Tableau.Propositional.Thms
import Silmaril.Proofs.Logic.Tableau.Propositional.Search

@[expose] public section

namespace Silmaril.Logic.Tableau.Propositional

open Silmaril.Logic.Institution.Examples.PL (Formula room)

variable {P : Type} [DecidableEq P]

/-- Search returns either a replayable refutation or a satisfiable branch. -/
theorem Branch.findCertificate_spec (b : Branch P) :
    match b.findCertificate with
    | some c => c.check b = true
    | none => ∃ v, b.Holds v :=
  Proofs.Logic.Tableau.Propositional.findCertificate_spec b

/-- The checker admits a certificate exactly for the unsatisfiable branches. -/
theorem Branch.exists_certificate_iff (b : Branch P) :
    (∃ c : Certificate, c.check b = true) ↔ b.Unsatisfiable :=
  Proofs.Logic.Tableau.Propositional.exists_certificate_iff b

/-- Checked refutations characterize entailment from finite propositional premises. -/
theorem Branch.exists_entailment_certificate_iff (Γ : List (Formula P)) (φ : Formula P) :
    (∃ c : Certificate, c.check (Branch.ofEntailment Γ φ) = true) ↔
      (room P).Entails {ψ | ψ ∈ Γ} φ :=
  (Branch.ofEntailment Γ φ).exists_certificate_iff.trans (Branch.unsatisfiable_ofEntailment_iff Γ φ)

end Silmaril.Logic.Tableau.Propositional
