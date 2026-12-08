module

public import Silmaril.Languages.Python.Symbolic.Response.Defs
import Silmaril.Proofs.Languages.Python.Symbolic.Response

public section
namespace Silmaril.Languages.Python.Symbolic.Response
open Core.Closure.Generator Machine.Response Semantics.SOS

theorem step_iff_derivation (service : Service) (before after : Memory) (reply : Reply) :
    Machine.Response.Step service before reply after ↔
      Derives (rules service) (.step before reply after) :=
  Proofs.step_iff_derivation service before after reply

theorem valid_iff_derivation (service : Service) (before : Memory) (candidate : Candidate) :
    Valid service before candidate ↔
      Derives (rules service) (.step before (.value candidate.value)
        ⟨before.heap, candidate.residual⟩) ∧
      before.frame.loop = some candidate.active ∧ candidate.active.pending = none :=
  Proofs.valid_iff_derivation service before candidate

theorem candidate_complete {service : Service} {before after : Memory} {reply : Reply}
    (step : Machine.Response.Step service before reply after) :
    ∃ candidate, Valid service before candidate ∧ reply = .value candidate.value ∧
      after = ⟨before.heap, candidate.residual⟩ := Proofs.candidate_complete step

theorem actual_continuation {frame residual : Frame} {active : Loop} {value : Local}
    (suspended : frame.loop = some active) (waiting : active.pending = none)
    (defined : (continuation frame active).write active.target value = .ok residual) :
    ∃ next, Core.Closure.Generator.decide frame = .ok (.request (.pull active.iterator) next) ∧
      next (.value value) = .ok residual := Proofs.actual_continuation suspended waiting defined

theorem check_iff_valid (service : Service) (before : Memory) (candidate : Candidate) :
    check service before candidate = true ↔ Valid service before candidate := by
  simp [check]

/-- Coverage requires that the schedule actually presents the complete answer,
including its substitution-like value and residual, not merely the rule shape. -/
theorem answer_coverage (service : Service) (before : Memory) (candidate : Candidate)
    (schedule : Nat → List Candidate)
    (encodableAnswer : ∃ tick, candidate ∈ schedule tick)
    (valid : Valid service before candidate) :
    ∃ tick, candidate ∈ answers service before (schedule tick) :=
  Proofs.answer_coverage service before candidate schedule encodableAnswer valid

end Silmaril.Languages.Python.Symbolic.Response
