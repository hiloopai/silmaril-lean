module

public import Silmaril.Languages.Python.Symbolic.LivePull.Runtime.Defs
import Silmaril.Proofs.Languages.Python.Symbolic.LivePull

public section
namespace Silmaril.Languages.Python.Symbolic.LivePull.Runtime.Proofs
open Core.Closure Core.Closure.Executor Machine.LivePull

theorem perform_iff (globals : GlobalLookup) (table : CodeTable)
    (heap reached : Heap) (address : Nat) (value : Int) :
    performGenerator Preparation.ordinary globals table heap (.pull address) =
      .ok (.value (.int value)) reached ↔ Performed heap address value reached := by
  unfold performGenerator Performed
  simp only [Preparation.ordinary, id_eq]
  cases recognized : Iterator.rangeCursor? heap .iterator ⟨address⟩ with
  | none => simp
  | some cursor =>
    cases advanced : cursor.advance with
    | none => simp [advanced]
    | some pair =>
      rcases pair with ⟨item, next⟩
      cases written : heap.write ⟨address⟩ (.rangeState .iterator next) <;>
        simp [advanced, written, and_assoc]

theorem machine_iff (globals : GlobalLookup) (table : CodeTable)
    (heap reached : Heap) (frame residual : Generator.Frame) (active : Generator.Loop) (value : Int)
    (suspended : frame.loop = some active) (waiting : active.pending = none) :
    Machine.LivePull.Step ⟨heap, frame⟩ (.value (.int value)) ⟨reached, residual⟩ ↔
      performGenerator Preparation.ordinary globals table heap (.pull active.iterator) =
        .ok (.value (.int value)) reached ∧
      (continuation frame active).write active.target (.int value) = .ok residual := by
  rw [perform_iff]
  constructor
  · intro step
    cases step with
    | pull suspended' _ recognized advanced written defined =>
      have same := Option.some.inj (suspended.symm.trans suspended')
      cases same
      exact ⟨⟨_, _, recognized, advanced, written⟩, defined⟩
  · rintro ⟨⟨cursor, next, recognized, advanced, written⟩, defined⟩
    exact .pull suspended waiting recognized advanced written defined

theorem request {frame : Generator.Frame} {active : Generator.Loop}
    (suspended : frame.loop = some active) (waiting : active.pending = none) :
    Generator.decide frame = .ok (.request (.pull active.iterator) (fun reply => match reply with
      | .value value => (continuation frame active).write active.target value
      | .exhausted => .ok { frame with loop := none }
      | _ => .error .reply)) := by
  simp only [Generator.decide, suspended, waiting]
  congr 3

/-- The committed cursor heap survives a continuation's undefined frame write. -/
theorem frame_failure {H Error : Type}
    (perform : H → Generator.Request → EStateM.Result Error H Generator.Reply)
    {frame : Generator.Frame} {active : Generator.Loop} {heap reached : H}
    {value : Generator.Local} {fault : Generator.Fault}
    (suspended : frame.loop = some active) (waiting : active.pending = none)
    (performed : perform heap (.pull active.iterator) = .ok (.value value) reached)
    (undefined : (continuation frame active).write active.target value = .error fault) (fuel : Nat) :
    Generator.run perform (fuel + 1) frame heap = (.refused fault, reached) := by
  simp [Generator.run, request suspended waiting, performed, undefined]

theorem run_success {H Error : Type}
    (perform : H → Generator.Request → EStateM.Result Error H Generator.Reply)
    {frame residual : Generator.Frame} {active : Generator.Loop} {heap reached : H}
    {value : Generator.Local}
    (suspended : frame.loop = some active) (waiting : active.pending = none)
    (performed : perform heap (.pull active.iterator) = .ok (.value value) reached)
    (defined : (continuation frame active).write active.target value = .ok residual) (fuel : Nat) :
    Generator.run perform (fuel + 1) frame heap = Generator.run perform fuel residual reached := by
  simp [Generator.run, request suspended waiting, performed, defined]

end Silmaril.Languages.Python.Symbolic.LivePull.Runtime.Proofs
