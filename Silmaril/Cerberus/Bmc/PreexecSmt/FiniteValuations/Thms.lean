module

public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Defs
public import Silmaril.Logic.BoolDomain.Thms
import Silmaril.Proofs.Cerberus.Bmc.PreexecSmt.FiniteValuations.Correctness

public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations

open Preexec Silmaril.Logic.Smt

/-- A single model supplies the same RF and clock values to every branch. It
satisfies the union iff it satisfies a member's entire script. -/
theorem holds_iff {σ : Type} {p : Preexecution σ} (m : Metadata p) (domain : List σ) (ρ : Model) :
    (script m domain).Holds ρ ↔ ∃ v ∈ domain, (m.script v).Holds ρ :=
  Proofs.holds_iff m domain ρ

/-- The script expresses an existential over both a supplied valuation and a finite witness. -/
theorem sat_iff {σ : Type} {p : Preexecution σ} (m : Metadata p) (domain : List σ) :
    (script m domain).Sat ↔ ∃ v ∈ domain, ∃ w : WitnessSmt.Choices (ids p).length,
      WitnessSmt.Passes (m.fixed v) w := Proofs.sat_iff m domain

/-- Exhaustive over the chosen Boolean carrier, not over source executions. -/
theorem sat_boolDomain_iff {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p) :
    (script m (Logic.boolDomain k)).Sat ↔ ∃ v : Fin k → Bool, ∃ w : WitnessSmt.Choices (ids p).length,
      WitnessSmt.Passes (m.fixed v) w := by
  simp only [sat_iff, Logic.mem_boolDomain, true_and]

/-- With the partition check, a successful branch produces a consistent
concrete report, regardless of the requested display and of any reported UB. -/
theorem sat_iff_checked {σ : Type} {p : Preexecution σ} (m : Metadata p) (domain : List σ)
    (hp : m.checkPartition = true) (display : Bool) : (script m domain).Sat ↔ ∃ v ∈ domain,
      ∃ w r, ConcreteRC11.run p v (m.candidate w) display = .ok (.checked r) ∧ r.consistent = true :=
  Proofs.sat_iff_checked m domain hp display

/-- No supplied valuation means there is no satisfying branch. -/
theorem empty_unsat {σ : Type} {p : Preexecution σ} (m : Metadata p) : ¬ (script m []).Sat := by
  simp [sat_iff]

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations
