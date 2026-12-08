module

public import Silmaril.Languages.Python.Symbolic.Response.Defs
import Silmaril.Semantics.SOS.Thms

public section
namespace Silmaril.Languages.Python.Symbolic.Response.Proofs
open Core.Closure.Generator Machine.Response Semantics.SOS

theorem sound {service : Service} {judgment : Judgment}
    (derived : Derives (rules service) judgment) : Meaning service judgment := by
  induction derived with
  | @apply rule member premises ih =>
    cases member with
    | response allocated accepted => exact ⟨allocated, accepted⟩
    | write defined => exact defined
    | @pull heap frame active value residual suspended waiting =>
      have response := ih (.response heap active.iterator value) (by simp)
      have defined := ih (.write (continuation frame active) active.target value residual) (by simp)
      exact .pull suspended waiting response.1 response.2 defined

theorem complete {service : Service} {before after : Memory} {reply : Reply}
    (step : Machine.Response.Step service before reply after) :
    Derives (rules service) (.step before reply after) := by
  cases step with
  | @pull heap frame residual active value suspended waiting allocated response defined =>
    refine Derives.apply (r := (⟨[Judgment.response heap active.iterator value,
      Judgment.write (continuation frame active) active.target value residual],
      Judgment.step ⟨heap, frame⟩ (.value value) ⟨heap, residual⟩⟩ : Rule Judgment)) ?_ ?_
    · exact Instance.pull suspended waiting
    · intro judgment member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact Derives.apply (r := ⟨[], _⟩) (Instance.response allocated response) (by simp)
      · exact Derives.apply (r := ⟨[], _⟩) (Instance.write defined) (by simp)

theorem step_iff_derivation (service : Service) (before after : Memory) (reply : Reply) :
    Machine.Response.Step service before reply after ↔
      Derives (rules service) (.step before reply after) :=
  ⟨complete, sound⟩

theorem valid_iff_derivation (service : Service) (before : Memory) (candidate : Candidate) :
    Valid service before candidate ↔
      Derives (rules service) (.step before (.value candidate.value)
        ⟨before.heap, candidate.residual⟩) ∧
      before.frame.loop = some candidate.active ∧ candidate.active.pending = none := by
  constructor
  · rintro ⟨suspended, waiting, allocated, response, defined⟩
    exact ⟨complete (.pull suspended waiting allocated response defined), suspended, waiting⟩
  · rintro ⟨derived, suspended, waiting⟩
    have step := sound derived
    cases step with
    | pull suspended' waiting' allocated response defined =>
      have same := Option.some.inj (suspended.symm.trans suspended')
      cases same
      exact ⟨suspended, waiting, allocated, response, defined⟩

/-- Completeness quantifies over the incoming reply and retains a finite
response/allocation/write witness with exactly the given heap and residual. -/
theorem candidate_complete {service : Service} {before after : Memory} {reply : Reply}
    (step : Machine.Response.Step service before reply after) :
    ∃ candidate, Valid service before candidate ∧ reply = .value candidate.value ∧
      after = ⟨before.heap, candidate.residual⟩ := by
  cases step with
  | pull suspended waiting allocated response defined =>
    exact ⟨⟨_, _, _⟩, ⟨suspended, waiting, allocated, response, defined⟩, rfl, rfl⟩

/-- The checked slice consumes precisely the real generator pull continuation. -/
theorem actual_continuation {frame residual : Frame} {active : Loop} {value : Local}
    (suspended : frame.loop = some active) (waiting : active.pending = none)
    (defined : (continuation frame active).write active.target value = .ok residual) :
    ∃ next, Core.Closure.Generator.decide frame = .ok (.request (.pull active.iterator) next) ∧
      next (.value value) = .ok residual := by
  refine ⟨(fun reply => match reply with
    | .value value => (continuation frame active).write active.target value
    | .exhausted => .ok { frame with loop := none }
    | _ => .error .reply), ?_, defined⟩
  simp only [Core.Closure.Generator.decide, suspended, waiting]
  congr 3

theorem answer_coverage (service : Service) (before : Memory) (candidate : Candidate)
    (schedule : Nat → List Candidate)
    (encodableAnswer : ∃ tick, candidate ∈ schedule tick)
    (valid : Valid service before candidate) :
    ∃ tick, candidate ∈ answers service before (schedule tick) := by
  obtain ⟨tick, member⟩ := encodableAnswer
  exact ⟨tick, by simp [answers, check, member, valid]⟩

end Silmaril.Languages.Python.Symbolic.Response.Proofs
