module

public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq.Defs

public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq

open Data.Tagged

universe u

/-- The checked source call agrees with the reference recurrence when its
operand is a sequence and its actual agrees with a Boolean test on its entries. -/
theorem CheckedCall.eval_eq_reference (call : CheckedCall)
    (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) (xs : List Value.{u}) (keep : Value.{u} → Bool)
    (input : call.evalInput policy invalid valuation = .tuple xs)
    (test : ∀ x ∈ xs, call.evalTest policy invalid valuation x = .boolean (keep x)) :
    call.eval policy invalid valuation = some (.tuple (selectSeqPrefix keep xs)) := by
  rw [CheckedCall.eval, input, Value.selectSeq_reference _ _ _ test]

end Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq
