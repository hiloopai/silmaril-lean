module

public import Silmaril.Languages.Python.Symbolic.Exhaustion.Runtime.Defs
import Silmaril.Proofs.Languages.Python.Symbolic.Exhaustion

public section
namespace Silmaril.Languages.Python.Symbolic.Exhaustion.Runtime.Proofs
open Core.Closure Core.Closure.Executor Machine.Exhaustion

theorem perform_iff {H : Type} (ops : Preparation H) (globals : GlobalLookup) (table : CodeTable)
    (heap : H) (address : Nat) :
    Executor.performGenerator ops globals table heap (.pull address) = .ok .exhausted heap ↔
      ExhaustedRequest ops heap address := by
  unfold Executor.performGenerator ExhaustedRequest
  cases recognized : Iterator.rangeCursor? (ops.project heap) .iterator ⟨address⟩ with
  | none => simp [recognized]
  | some cursor =>
    cases advanced : cursor.advance with
    | none => simp [recognized, advanced]
    | some pair =>
      rcases pair with ⟨value, next⟩
      cases written : ops.write heap ⟨address⟩ (.rangeState .iterator next) <;> simp [recognized, advanced, written]

theorem machine_iff {H : Type} (ops : Preparation H) (globals : GlobalLookup) (table : CodeTable)
    (heap : H) (frame : Generator.Frame) (active : Generator.Loop)
    (suspended : frame.loop = some active) (waiting : active.pending = none) :
    Machine.Exhaustion.Step ⟨ops.project heap, frame⟩ .exhausted ⟨ops.project heap, resume frame⟩ ↔
      Executor.performGenerator ops globals table heap (.pull active.iterator) = .ok .exhausted heap := by
  rw [perform_iff]
  constructor
  · intro step
    cases step with
    | exhausted suspended' _ recognized done =>
      have same := Option.some.inj (suspended.symm.trans suspended')
      cases same
      exact ⟨_, recognized, done⟩
  · rintro ⟨cursor, recognized, done⟩
    exact .exhausted suspended waiting recognized done

/-- External errors retain the reached heap and remain failures of the runner;
they are not successful exhaustion replies. No assumption of statelessness. -/
theorem external_failure {H Error : Type}
    (perform : H → Generator.Request → EStateM.Result Error H Generator.Reply)
    {frame : Generator.Frame} {active : Generator.Loop} {heap reached : H} {error : Error}
    (suspended : frame.loop = some active) (waiting : active.pending = none)
    (failed : perform heap (.pull active.iterator) = .error error reached) (fuel : Nat) :
    Generator.run perform (fuel + 1) frame heap = (.failed error, reached) := by
  obtain ⟨next, request, _⟩ := Exhaustion.Proofs.actual_continuation suspended waiting
  simp [Generator.run, request, failed]

end Silmaril.Languages.Python.Symbolic.Exhaustion.Runtime.Proofs
