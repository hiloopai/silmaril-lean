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

-- collapseUBToError retracts ErrorSet.toMixed (safe inputs)
example : collapseUBToError (Reason := Bool) "ub!"
    (ErrorSet.toMixed ({Except.ok 1} : Set (Except String Nat))) = {Except.ok 1} :=
  collapseUBToError_errorSet_toMixed _ _

-- liftErrorToUB retracts UBOutcome.toMixed (no errors to lift)
example : liftErrorToUB (Error := String) id
    (UBOutcome.toMixed (UB.Explicit.defined {42} : UBOutcome Nat Bool)) =
    UB.Explicit.defined {42} :=
  liftErrorToUB_toMixed _

-- eraseError is below liftErrorToUB (lifting preserves more)
example : eraseError (UB.Explicit.defined {Except.ok 42} : MixedOutcome Bool Nat Unit) ≤
    liftErrorToUB id (UB.Explicit.defined {Except.ok 42} : MixedOutcome Bool Nat Unit) :=
  eraseError_le_liftErrorToUB _

/-! ## Deterministic non-closure -/

-- The join of distinct det values is not det (nondeterministic completion)
example : ∃ (v w : Nat), v ≠ w ∧
    ¬ ∃ x, detOk (Error := Bool) (Reason := Unit) v ⊔
            detOk (Error := Bool) (Reason := Unit) w =
            detOk (Error := Bool) (Reason := Unit) x :=
  detOk_sup_not_det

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

/-! ## Stateless evaluators -/

-- Stateless: Stmt → Outcome, no state parameter
private def statelessEval : StatelessEval String (MixedOutcome Bool Nat Unit) :=
  fun _stmt => UB.Explicit.defined {Except.ok 42}

-- Stateless with pointwise order
example : StatelessEval.instPartialOrder (Stmt := String)
    (Outcome := MixedOutcome Bool Nat Unit) = StatelessEval.instPartialOrder := rfl

/-! ## Unit-state isomorphism -/

-- Lift a stateless evaluator to Unit state
private def lifted : Eval String Unit (MixedOutcome Bool Nat Unit) :=
  StatelessEval.liftUnit statelessEval

-- Project back
example : Eval.projectUnit lifted = statelessEval := rfl

-- Round trip through the equivalence
example : unitStateEquiv.symm (unitStateEquiv statelessEval) = statelessEval := by
  simp [unitStateEquiv]

/-! ## Pure-success subcase -/

-- Pure outcome is just a set of values
example : PureOutcome Nat = Set Nat := rfl

-- Embedding into UB outcome is always safe
example : (PureOutcome.toUB (Reason := Bool) {1, 2, 3}).Safe :=
  pureOutcome_toUB_safe _

-- Embedding into mixed outcome is always safe
example : (PureOutcome.toMixed (Error := String) (Reason := Bool) {1, 2, 3}).Safe :=
  pureOutcome_toMixed_safe _

-- Deterministic pure outcome
example : detPure 42 = ({42} : PureOutcome Nat) := rfl

/-! ## Flattening maps -/

-- mapTotal applies a function to all results, keeping reasons
example : mapTotal (· + 1) (UB.Explicit.defined {1, 2} : UBOutcome Nat Unit)
    = UB.Explicit.defined ((· + 1) '' {1, 2}) := rfl

-- mapTotal is functorial
example : mapTotal id (UB.Explicit.defined {1, 2} : UBOutcome Nat Unit)
    = UB.Explicit.defined {1, 2} :=
  mapTotal_id _

-- mapUBPartial with pure injection is identity
example : mapUBPartial Except.ok (UB.Explicit.defined {1, 2} : UBOutcome Nat Unit)
    = UB.Explicit.defined {1, 2} :=
  mapUBPartial_ok _

end Silmaril.Relational.Outcome.Examples
