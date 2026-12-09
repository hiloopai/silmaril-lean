module

public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Thms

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

/-! ### Mixed profile

The operand hypotheses are `Slices.Denotes` facts, so the expanded `\o`,
`SubSeq`, `Append`, `Head` and `Tail` equations in `Slices` supply them. -/

theorem MixedCall.eval_eq_reference (call : MixedCall)
    (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) (xs : List Value.{u}) (keep : Value.{u} → Bool)
    (input : call.evalInput policy collection valuation = .tuple xs)
    (test : ∀ x ∈ xs, call.evalTest policy collection valuation x = .boolean (keep x)) :
    call.eval policy collection valuation = some (.tuple (selectSeqPrefix keep xs)) := by
  rw [MixedCall.eval, input, Value.selectSeq_reference _ _ _ test]

/-- An operand that denotes a sequence composes with the reference recurrence:
the call keeps exactly the entries that pass the Boolean test, in order. -/
theorem MixedCall.eval_of_denotes (call : MixedCall)
    (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) {xs : List Value.{u}} (keep : Value.{u} → Bool)
    (input : Slices.Denotes policy collection valuation call.input (.tuple xs))
    (test : ∀ x ∈ xs, call.evalTest policy collection valuation x = .boolean (keep x)) :
    call.eval policy collection valuation = some (.tuple (xs.filter keep)) := by
  rw [← selectSeqPrefix_eq_filter]
  exact call.eval_eq_reference policy collection valuation xs keep (input _) test

/-- An operand that does not denote a sequence is outside the interpretation. -/
theorem MixedCall.eval_of_nonsequence (call : MixedCall)
    (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) {v : Value.{u}}
    (input : Slices.Denotes policy collection valuation call.input v) (h : v.asSequence = none) :
    call.eval policy collection valuation = none := by
  rw [MixedCall.eval, MixedCall.evalInput, input]
  exact Value.selectSeq_nonsequence _ h

/-- A non-Boolean test result at any entry is outside the interpretation. -/
theorem MixedCall.eval_of_nonboolean (call : MixedCall)
    (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) {xs : List Value.{u}} {x : Value.{u}}
    (input : Slices.Denotes policy collection valuation call.input (.tuple xs)) (hx : x ∈ xs)
    (bad : ∀ b : Bool, call.evalTest policy collection valuation x ≠ .boolean b) :
    call.eval policy collection valuation = none := by
  rw [MixedCall.eval, MixedCall.evalInput, input]
  exact Value.selectSeq_nonboolean _ xs hx bad

end Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq
