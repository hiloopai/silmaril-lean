module

public import Silmaril.Languages.Python.Core.Closure.Call.PositionalDefaults.Defs
import Silmaril.Proofs.Languages.Python.Core.Closure.Call.PositionalDefaults.Correctness

public section
namespace Silmaril.Proofs.Languages.Python.Core.Closure.Call.PositionalDefaults

open Silmaril.Languages.Python.Core.Closure
open Call
open Call.PositionalDefaults

variable {layout : Layout} {parameters : Parameters layout}

theorem collectorFixed_values {saved : PositionalDefaults parameters}
    {fixed : PositionalDefaults (fixedPrefix parameters)} (checked : saved.collectorFixed? = some fixed) :
    fixed.values = saved.values := by
  unfold collectorFixed? at checked
  split at checked <;> try contradiction
  split at checked <;> try contradiction
  split at checked <;> try contradiction
  cases checked
  rfl

theorem splitCollector_iff {defaults : PositionalDefaults parameters} {supplied fixed excess : List Value} :
    defaults.splitCollector supplied = .ok (fixed, excess) ↔
      defaults.required ≤ (supplied.take parameters.slots.length).length ∧
      fixed = supplied.take parameters.slots.length ++
        defaults.values.drop ((supplied.take parameters.slots.length).length - defaults.required) ∧
      excess = supplied.drop parameters.slots.length := by
  unfold splitCollector
  cases prepared : defaults.complete (supplied.take parameters.slots.length) with
  | error failure =>
    simp only [Except.map, reduceCtorEq, false_iff]
    rintro ⟨enough, rfl, _⟩
    have ok := (complete_iff (defaults := defaults)).mpr ⟨enough, List.length_take_le .., rfl⟩
    rw [prepared] at ok
    contradiction
  | ok values =>
    obtain ⟨enough, _, rfl⟩ := complete_iff.mp prepared
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, enough, true_and, eq_comm]

end Silmaril.Proofs.Languages.Python.Core.Closure.Call.PositionalDefaults
