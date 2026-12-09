module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Staged.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.Staged.Correctness
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Staged

open Preexec (ThreadId)
open Silmaril.Logic.Smt

/-- The finite enumeration covers every passing pair; no branch or RF choice
is imported from the reference execution. -/
theorem cases_complete {s : Shape} {t : ThreadId} {v : ReadValues} {w : WitnessSmt.Choices Rows}
    (hw : s.Bounded t v w) : v ∈ readCases s :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.Staged.cases_complete hw

/-- In a satisfying model the case's guard and result values are exactly the
payloads read back from the model's own RF selectors. -/
theorem decode {s : Shape} {t : ThreadId} {v : ReadValues} (c : Case s t v) {ρ : Model}
    (h : (script c).Holds ρ) :
    ∃ hr : @WitnessSmt.InRange Rows ρ,
      let w := WitnessSmt.decode ρ hr
      WitnessSmt.Represents ρ w ∧ s.Bounded t v w ∧ s.recover w = some v :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.Staged.decode c h

/-- The passing model's own selectors read from the prefix and selected arm.
The decoded witness is unchanged, including its clocks. -/
theorem decodeSources {s : Shape} {t : ThreadId} {v : ReadValues} (c : Case s t v) {ρ : Model}
    (h : (script c).Holds ρ) :
    ∃ hr : @WitnessSmt.InRange Rows ρ,
      let w := WitnessSmt.decode ρ hr
      WitnessSmt.Represents ρ w ∧ s.Bounded t v w ∧ s.recover w = some v ∧
      w.rf ReadSite.guard.index = 1 ∧ w.rf ReadSite.result.index = (if s.body.taken v then 3 else 4) := by
  obtain ⟨hr, represents, bounded, recovered⟩ := decode c h
  exact ⟨hr, represents, bounded, recovered, s.acceptedReads t v _ bounded⟩

/-- Once the whole family compiles, any passing witness extends in its case
without changing its RF selectors or clocks. -/
theorem extend {s : Shape} {t : ThreadId} (family : Family s t (readCases s))
    {v : ReadValues} {w : WitnessSmt.Choices Rows} (hw : s.Bounded t v w) :
    ∃ hv : v ∈ readCases s, ∃ τ, (script (family v hv)).Holds τ ∧
      FiniteGuarded.Staged.Agrees (WitnessSmt.declarations Rows) (WitnessSmt.encode w) τ :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.Staged.extend family hw

theorem sat_iff {s : Shape} {t : ThreadId} (family : Family s t (readCases s)) :
    (∃ (v : ReadValues) (hv : v ∈ readCases s), (script (family v hv)).Sat) ↔
      ∃ v w, s.Bounded t v w :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.Staged.sat_iff family

end Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Staged
