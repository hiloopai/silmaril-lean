module

public import Silmaril.Languages.Python.Core.Closure.Call.PositionalDefaults.Defs
public import Silmaril.Languages.Python.Core.Closure.Call.Thms
import Silmaril.Proofs.Languages.Python.Core.Closure.Call.PositionalDefaults.Correctness
import Silmaril.Proofs.Languages.Python.Core.Closure.Call.PositionalDefaults.Collector

public section

namespace Silmaril.Languages.Python.Core.Closure.Call.PositionalDefaults

variable {layout : Layout} {parameters : Parameters layout} {defaults : PositionalDefaults parameters}
  {supplied arguments : List Value} {before after : Environment layout}

theorem collectorFixed_values {fixed : PositionalDefaults (fixedPrefix parameters)}
    (checked : defaults.collectorFixed? = some fixed) : fixed.values = defaults.values :=
  Proofs.Languages.Python.Core.Closure.Call.PositionalDefaults.collectorFixed_values checked

/-- Supplied operands occupy only the reached fixed prefix; only its omitted
suffix reads saved values. The collector receives the disjoint overflow. -/
theorem splitCollector_iff {fixed excess : List Value} :
    defaults.splitCollector supplied = .ok (fixed, excess) ↔
      defaults.required ≤ (supplied.take parameters.slots.length).length ∧
      fixed = supplied.take parameters.slots.length ++
        defaults.values.drop ((supplied.take parameters.slots.length).length - defaults.required) ∧
      excess = supplied.drop parameters.slots.length :=
  Proofs.Languages.Python.Core.Closure.Call.PositionalDefaults.splitCollector_iff

theorem splitCollector_missing (missing : supplied.length < defaults.required) :
    defaults.splitCollector supplied = .error (.defined (.positionalArity defaults.required supplied.length)) := by
  have under := missing.le.trans (Nat.sub_le parameters.slots.length defaults.values.length)
  simp [splitCollector, List.take_of_length_le under, complete, missing, Except.map]

theorem complete_iff :
    defaults.complete supplied = .ok arguments ↔
      defaults.required ≤ supplied.length ∧ supplied.length ≤ parameters.slots.length ∧
        arguments = supplied ++ defaults.values.drop (supplied.length - defaults.required) :=
  Proofs.Languages.Python.Core.Closure.Call.PositionalDefaults.complete_iff

theorem complete_length (completed : defaults.complete supplied = .ok arguments) :
    arguments.length = parameters.slots.length :=
  Proofs.Languages.Python.Core.Closure.Call.PositionalDefaults.complete_length completed

theorem complete_prefix (completed : defaults.complete supplied = .ok arguments) :
    arguments.take supplied.length = supplied := by
  rw [(complete_iff.mp completed).2.2]
  simp

theorem complete_full (arity : supplied.length = parameters.slots.length) :
    defaults.complete supplied = .ok supplied :=
  Proofs.Languages.Python.Core.Closure.Call.PositionalDefaults.complete_full arity

theorem bind_full (arity : supplied.length = parameters.slots.length) :
    defaults.bind supplied before = bindPositional parameters supplied before := by
  simp [bind, complete_full arity, Except.bind]

theorem bind_iff :
    defaults.bind supplied before = .ok after ↔
      ∃ arguments, defaults.complete supplied = .ok arguments ∧
        Writes (parameters.slots.zip arguments) before after :=
  Proofs.Languages.Python.Core.Closure.Call.PositionalDefaults.bind_iff

theorem bind_read (completed : defaults.complete supplied = .ok arguments)
    (bound : defaults.bind supplied before = .ok after) (unique : Function.Injective before.2.owned)
    {slot : ParameterSlot layout} {value : Value} (member : (slot, value) ∈ parameters.slots.zip arguments) :
    after.2.read after.1 slot.slot = .ok value :=
  Call.bind_read (by simpa only [bind, completed, Except.bind] using bound) unique member

theorem bind_too_few (missing : supplied.length < defaults.required) :
    defaults.bind supplied before = .error (.defined (.positionalArity defaults.required supplied.length)) := by
  simp [bind, complete, missing, Except.bind]

theorem bind_too_many (extra : parameters.slots.length < supplied.length) :
    defaults.bind supplied before = .error (.defined (.positionalArity parameters.slots.length supplied.length)) := by
  have enough : ¬ supplied.length < defaults.required := Nat.not_lt.mpr ((Nat.sub_le _ _).trans extra.le)
  simp [bind, complete, enough, extra, Except.bind]

end Silmaril.Languages.Python.Core.Closure.Call.PositionalDefaults
