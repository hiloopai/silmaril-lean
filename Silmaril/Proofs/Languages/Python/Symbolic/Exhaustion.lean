module

public import Silmaril.Languages.Python.Symbolic.Exhaustion.Defs

public section
namespace Silmaril.Languages.Python.Symbolic.Exhaustion.Proofs
open Core.Closure Machine.Exhaustion Semantics.SOS

theorem sound {judgment : Judgment} (derived : Derives rules judgment) : Meaning judgment := by
  induction derived with
  | @apply rule member premises ih =>
    cases member with
    | cursor recognized => exact recognized
    | finished done => exact done
    | @exhausted heap frame active cursor suspended waiting =>
      exact .exhausted suspended waiting
        (ih (.cursor heap active.iterator cursor) (by simp))
        (ih (.finished cursor) (by simp))

theorem complete {before after : Memory} {reply : Generator.Reply}
    (step : Machine.Exhaustion.Step before reply after) :
    Derives rules (.step before reply after) := by
  cases step with
  | @exhausted heap frame active cursor suspended waiting recognized finished =>
    refine Derives.apply (r := (⟨[Judgment.cursor heap active.iterator cursor,
      Judgment.finished cursor], .step ⟨heap, frame⟩ .exhausted ⟨heap, resume frame⟩⟩ : Rule Judgment)) ?_ ?_
    · exact Instance.exhausted suspended waiting
    · intro judgment member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact Derives.apply (r := ⟨[], _⟩) (Instance.cursor recognized) (by simp)
      · exact Derives.apply (r := ⟨[], _⟩) (Instance.finished finished) (by simp)

theorem step_iff_derivation (before after : Memory) (reply : Generator.Reply) :
    Machine.Exhaustion.Step before reply after ↔ Derives rules (.step before reply after) :=
  ⟨complete, sound⟩

theorem invalid_not_step {heap : Heap} {frame : Generator.Frame} {active : Generator.Loop}
    (suspended : frame.loop = some active)
    (invalid : Iterator.rangeCursor? heap .iterator ⟨active.iterator⟩ = none)
    (reply : Generator.Reply) (after : Memory) :
    ¬ Machine.Exhaustion.Step ⟨heap, frame⟩ reply after := by
  intro step
  cases step with
  | exhausted suspended' _ recognized _ =>
    have same := Option.some.inj (suspended.symm.trans suspended')
    cases same
    simp [invalid] at recognized

theorem live_not_step {heap : Heap} {frame : Generator.Frame} {active : Generator.Loop}
    {cursor : Iterator.RangeCursor} (suspended : frame.loop = some active)
    (recognized : Iterator.rangeCursor? heap .iterator ⟨active.iterator⟩ = some cursor)
    (live : cursor.advance ≠ none) (reply : Generator.Reply) (after : Memory) :
    ¬ Machine.Exhaustion.Step ⟨heap, frame⟩ reply after := by
  intro step
  cases step with
  | exhausted suspended' _ recognized' finished =>
    have same := Option.some.inj (suspended.symm.trans suspended')
    cases same
    have equal := Option.some.inj (recognized.symm.trans recognized')
    cases equal
    exact live finished

theorem actual_continuation {frame : Generator.Frame} {active : Generator.Loop}
    (suspended : frame.loop = some active) (waiting : active.pending = none) :
    ∃ next, Generator.decide frame = .ok (.request (.pull active.iterator) next) ∧
      next .exhausted = .ok (resume frame) := by
  refine ⟨(fun reply => match reply with
    | .value value => ({ frame with loop := some { active with pending := some active.body } }).write active.target value
    | .exhausted => .ok (resume frame)
    | _ => .error .reply), ?_, rfl⟩
  simp only [Generator.decide, suspended, waiting]
  congr 3

end Silmaril.Languages.Python.Symbolic.Exhaustion.Proofs
