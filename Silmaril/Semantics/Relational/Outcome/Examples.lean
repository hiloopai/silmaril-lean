module

public import Silmaril.Semantics.Relational.Outcome.Thms

/-! Checked examples using only the public outcome interface. -/

namespace Silmaril.Relational.Outcome.Examples

/-! ## Carrier instances -/

example : CompleteLattice (MixedOutcome Bool Nat Bool) := inferInstance

noncomputable example : CompleteLattice (CatMixedOutcome Bool Nat) := inferInstance

example : Lattice (SafetyOrd Bool Nat Bool) := SafetyOrd.instLattice

example : BoundedOrder (SafetyOrd Bool Nat Bool) := SafetyOrd.instBoundedOrder

/-! ## The safety order is explicitly a bounded lattice -/

-- Top: every result, no UB
example : (⊤ : SafetyOrd Bool Nat Bool).val = (Set.univ, ∅) := rfl

-- Bottom: no results, all UB reasons
example : (⊥ : SafetyOrd Bool Nat Bool).val = (∅, Set.univ) := rfl

/-! ## Sup and inf in the safety order -/

-- Sup is union of results, intersection of reasons
private def a1 : SafetyOrd Bool Nat Bool :=
  SafetyOrd.mk ({Except.ok 1}, {true})
private def a2 : SafetyOrd Bool Nat Bool :=
  SafetyOrd.mk ({Except.ok 2}, {false})

example : (a1 ⊔ a2).val.results = {Except.ok 1} ∪ {Except.ok 2} := rfl
example : (a1 ⊔ a2).val.reasons = {true} ∩ {false} := rfl

-- Inf is intersection of results, union of reasons
example : (a1 ⊓ a2).val.results = {Except.ok 1} ∩ {Except.ok 2} := rfl
example : (a1 ⊓ a2).val.reasons = {true} ∪ {false} := rfl

/-! ## Deterministic embedding -/

-- A deterministic ok value embeds as a singleton
example : (detOk (Error := Bool) (Reason := Unit) 42).results = {Except.ok 42} := rfl

-- A deterministic error embeds as a singleton
example : (detErr (Value := Nat) (Reason := Unit) true).results = {Except.error true} := rfl

-- Deterministic embeddings are safe (no UB)
example : (detOk (Error := Bool) (Reason := Unit) 42).Safe := rfl

example : (detErr (Value := Nat) (Reason := Unit) true).Safe := rfl

/-! ## Stuck vs UB distinction -/

-- Stuck has no results and no UB
example : (stuck : UBOutcome Nat Unit) = ⊥ := stuck_eq_bot

-- UB has no results but has a UB reason
example : (ub () : UBOutcome Nat Unit).reasons = {()} := rfl
example : (ub () : UBOutcome Nat Unit).results = ∅ := rfl

-- These are distinct
example : (stuck : UBOutcome Nat Unit) ≠ ub () := by
  intro h
  have : (stuck : UBOutcome Nat Unit).reasons = (ub ()).reasons :=
    congrArg UB.Explicit.reasons h
  simp [stuck, ub, UB.Explicit.undefined, UB.Explicit.reasons] at this

/-! ## Conversion round trips -/

-- dropUB then toMixed loses UB
example : dropUB (ErrorSet.toMixed (Reason := Bool) ({Except.ok 1} : Set (Except String Nat)))
    = {Except.ok 1} :=
  dropUB_errorSet_toMixed _

/-! ## Safety order examples -/

-- An outcome with more results and fewer UB reasons is higher in the safety order
private def fewerResults : SafetyOrd Bool Nat Bool :=
  SafetyOrd.mk ({Except.ok 1}, {true})

private def moreResults : SafetyOrd Bool Nat Bool :=
  SafetyOrd.mk ({Except.ok 1, Except.ok 2}, ∅)

-- fewerResults ≤ moreResults in safety: going up means more results, fewer UB
example : fewerResults ≤ moreResults :=
  ⟨Set.subset_union_left, Set.empty_subset _⟩

-- But in the standard Explicit order, the UB direction is not reversed:
-- fewerResults.val ≤ moreResults.val would need {true} ⊆ ∅, which fails
example : ¬ (fewerResults.val ≤ moreResults.val) := by
  intro ⟨_, hr⟩
  have : true ∈ (∅ : Set Bool) := hr (Set.mem_singleton _)
  exact Set.not_mem_empty _ this

/-! ## Read-only vs writable evaluators -/

-- Read-only: outcome has no state in the result
private def readOnlyEval : Eval String Nat (MixedOutcome Bool Nat Unit) :=
  fun _stmt _state => UB.Explicit.defined {Except.ok 42}

-- Writable: outcome has state × value in the result
private def writableEval : Eval String Nat (MixedOutcome Bool (Nat × Nat) Unit) :=
  fun _stmt state => UB.Explicit.defined {Except.ok (state + 1, 42)}

end Silmaril.Relational.Outcome.Examples
