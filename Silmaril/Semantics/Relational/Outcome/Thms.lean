module

public import Silmaril.Semantics.Relational.Outcome.Defs
public import Silmaril.Semantics.Relational.UB.Bind.Defs
public import Mathlib.Order.GaloisConnection.Basic
import Silmaril.Proofs.Semantics.Relational.Outcome.Algebra

/-!
# Theorems for the outcome algebra

Public interface for the Galois connections between outcome conversions,
safety-order lattice properties, deterministic embedding, pointwise evaluator
lift, and counterexamples distinguishing the safety order from both the
standard `Explicit` order and catastrophic refinement.

## Galois connections

* `toMixed_eraseError_gc`: `UBOutcome.toMixed ⊣ eraseError` in the standard
  `Explicit` order. Embedding error-free UB outcomes into the mixed carrier
  is left adjoint to erasing errors.

* `errorSet_toMixed_dropUB_gc`: `ErrorSet.toMixed ⊣ dropUB` in the standard
  `Explicit` order. Embedding a pure error set (no UB) into the mixed
  carrier is left adjoint to dropping UB reasons.

## Safety order

* The safety order is a bounded lattice on `SafetyOrd`:
  - `a ≤ₛ b ↔ a.results ⊆ b.results ∧ b.reasons ⊆ a.reasons`
  - Going up means more behaviours, fewer UB reasons.
  - **Top** `(Set.univ, ∅)`: every result, no UB.
  - **Bottom** `(∅, Set.univ)`: no results, every UB reason.
  - **Join**: union of results, intersection of reasons.
  - **Meet**: intersection of results, union of reasons.

* The safety order is **not** the standard Explicit order
  (`safety_ne_explicit_order`) and **not** catastrophic refinement
  (`safety_ne_catastrophic_refinement`).

* Bind is **not** monotone in the safety order without side conditions
  (`bind_not_safety_monotone`): the larger model's extra results can
  reach continuations that introduce UB. Condition for monotonicity:
  the continuation must be safe at every result the larger model adds.

## Collapse and lift preservation laws

* `collapseUBToError` is **not** monotone (`collapseUBToError_not_monotone`):
  adding a UB reason replaces all results with the single error.
* `collapseUBToError_errorSet_toMixed`: retracts `ErrorSet.toMixed` on safe
  inputs.
* `liftErrorToUB_monotone`: monotone in the standard Explicit order.
* `liftErrorToUB_toMixed`: retracts `UBOutcome.toMixed` (no errors to lift).
* `eraseError_le_liftErrorToUB`: erasing errors is below lifting them, since
  lifting preserves the error-derived UB reasons that erasing discards.

Neither `collapseUBToError` nor `liftErrorToUB` forms a Galois connection
with its corresponding embedding: `collapseUBToError` is not monotone, and
`liftErrorToUB` satisfies the unit `liftErrorToUB ∘ toMixed = id` but the
counit `toMixed ∘ liftErrorToUB ≤ id` holds only for error-free outcomes.

## Deterministic embedding

* `detOk_safety_le_iff`: singleton embeddings are comparable in the safety
  order exactly when equal.
* `detOk_sup_not_det`: the join of two distinct deterministic values is
  **not** deterministic. The nondeterministic carrier is the free
  join-completion of the deterministic singletons.

## Pointwise evaluator lift

* `Eval.instPartialOrder`, `StatelessEval.instPartialOrder`: the pointwise
  order on evaluators inherits the outcome order.
* `eval_safety_top/bot`, `stateless_safety_top/bot`: constant-top and
  constant-bottom evaluators are bounds.

## Unit-state isomorphism

* `unitStateEquiv`: `StatelessEval Stmt Outcome ≃ Eval Stmt Unit Outcome`.
* `unitStateEquiv_orderIso`, `projectUnit_le_iff`: order-preserving in both
  directions.
* `projectUnit_liftUnit`, `liftUnit_projectUnit`: round trips.

## Pure-success subcase

* `PureOutcome Value = Set Value` with embeddings `toUB`, `toMixed` that are
  always safe (`pureOutcome_toUB_safe`, `pureOutcome_toMixed_safe`).

## Flattening maps (for the category worker)

* `mapTotal f`: covariant total map, functorial (`mapTotal_id`, `mapTotal_comp`),
  monotone (`mapTotal_monotone`).
* `mapTotalMixed f`: same for mixed outcomes.
* `mapUBPartial f`: Kleisli arrow for the UB monad (`mapUBPartial_ok`),
  monotone (`mapUBPartial_monotone`).
* `mapUBPartialMixed f`: same for mixed outcomes, leaving errors through.
* Input maps: `StatelessEval.mapInput`, `Eval.mapStmt` (contravariant).
* Output maps: `StatelessEval.mapOutput`, `Eval.mapOutcome` (covariant).
-/

public section

namespace Silmaril.Relational.Outcome

open Silmaril.Relational.UB

variable {Error Value Reason : Type*}

/-! ## Galois connections -/

/-- `eraseError ∘ toMixed = id`. -/
theorem eraseError_toMixed (sem : UBOutcome Value Reason) :
    eraseError (UBOutcome.toMixed (Error := Error) sem) = sem :=
  Proofs.Relational.Outcome.eraseError_toMixed sem

/-- `toMixed ≤ spec ↔ · ≤ eraseError spec` in the standard Explicit order. -/
theorem toMixed_eraseError_gc :
    GaloisConnection
      (UBOutcome.toMixed (Error := Error) (Value := Value) (Reason := Reason))
      eraseError :=
  Proofs.Relational.Outcome.toMixed_eraseError_gc

/-- `dropUB ∘ ErrorSet.toMixed = id`. -/
theorem dropUB_errorSet_toMixed (s : Set (Except Error Value)) :
    dropUB (ErrorSet.toMixed (Reason := Reason) s) = s :=
  Proofs.Relational.Outcome.dropUB_errorSet_toMixed s

/-- `ErrorSet.toMixed ≤ spec ↔ · ⊆ dropUB spec` in the standard Explicit order. -/
theorem errorSet_toMixed_dropUB_gc :
    GaloisConnection
      (ErrorSet.toMixed (Error := Error) (Value := Value) (Reason := Reason))
      dropUB :=
  Proofs.Relational.Outcome.errorSet_toMixed_dropUB_gc

/-- `eraseError` is monotone. -/
theorem eraseError_monotone :
    Monotone (eraseError (Error := Error) (Value := Value) (Reason := Reason)) :=
  Proofs.Relational.Outcome.eraseError_monotone

/-- `UBOutcome.toMixed` is monotone. -/
theorem toMixed_monotone :
    Monotone (UBOutcome.toMixed (Error := Error) (Value := Value) (Reason := Reason)) :=
  Proofs.Relational.Outcome.toMixed_monotone

/-- `toMixed (eraseError sem) ≤ sem`: the round trip from mixed through
erase-then-embed loses errors. -/
theorem toMixed_eraseError_le (sem : MixedOutcome Error Value Reason) :
    UBOutcome.toMixed (eraseError sem) ≤ sem :=
  Proofs.Relational.Outcome.toMixed_eraseError_le sem

/-- `ErrorSet.toMixed (dropUB sem) ≤ sem`: the round trip from mixed through
drop-then-embed loses UB. -/
theorem errorSet_toMixed_dropUB_le (sem : MixedOutcome Error Value Reason) :
    ErrorSet.toMixed (dropUB sem) ≤ sem :=
  Proofs.Relational.Outcome.errorSet_toMixed_dropUB_le sem

/-! ## collapseUBToError -/

theorem collapseUBToError_of_safe {ubError : Error}
    {sem : MixedOutcome Error Value Reason} (safe : sem.Safe) :
    collapseUBToError ubError sem = sem.results :=
  Proofs.Relational.Outcome.collapseUBToError_of_safe safe

theorem collapseUBToError_of_not_safe {ubError : Error}
    {sem : MixedOutcome Error Value Reason} (hunsafe : ¬ sem.Safe) :
    collapseUBToError ubError sem = {Except.error ubError} :=
  Proofs.Relational.Outcome.collapseUBToError_of_not_safe hunsafe

/-- `collapseUBToError` is **not** monotone. -/
theorem collapseUBToError_not_monotone :
    ¬ Monotone (fun sem => collapseUBToError (Error := Bool) (Value := Nat) (Reason := Unit)
      true sem) :=
  Proofs.Relational.Outcome.collapseUBToError_not_monotone

/-- `collapseUBToError` retracts `ErrorSet.toMixed` (which is always safe). -/
theorem collapseUBToError_errorSet_toMixed (ubError : Error)
    (s : Set (Except Error Value)) :
    collapseUBToError (Reason := Reason) ubError (ErrorSet.toMixed s) = s :=
  Proofs.Relational.Outcome.collapseUBToError_errorSet_toMixed ubError s

/-! ## liftErrorToUB preservation laws -/

/-- `liftErrorToUB inject` is monotone. -/
theorem liftErrorToUB_monotone {inject : Error → Reason} :
    Monotone (liftErrorToUB inject (Error := Error) (Value := Value) (Reason := Reason)) :=
  Proofs.Relational.Outcome.liftErrorToUB_monotone

/-- `liftErrorToUB inject` retracts `UBOutcome.toMixed`. -/
theorem liftErrorToUB_toMixed {inject : Error → Reason} (sem : UBOutcome Value Reason) :
    liftErrorToUB inject (UBOutcome.toMixed (Error := Error) sem) = sem :=
  Proofs.Relational.Outcome.liftErrorToUB_toMixed sem

/-- `eraseError sem ≤ liftErrorToUB inject sem`: erasing errors is below
lifting them in the standard Explicit order. -/
theorem eraseError_le_liftErrorToUB {inject : Error → Reason}
    (sem : MixedOutcome Error Value Reason) :
    eraseError sem ≤ liftErrorToUB inject sem :=
  Proofs.Relational.Outcome.eraseError_le_liftErrorToUB sem

/-! ## Deterministic embedding: not closed under joins -/

/-- The join of two distinct deterministic values is not deterministic.
The nondeterministic carrier is the free join-completion. -/
theorem detOk_sup_not_det :
    ∃ (v w : Nat), v ≠ w ∧
      ¬ ∃ x, detOk (Error := Bool) (Reason := Unit) v ⊔
              detOk (Error := Bool) (Reason := Unit) w =
              detOk (Error := Bool) (Reason := Unit) x :=
  Proofs.Relational.Outcome.detOk_sup_not_det

/-! ## Safety order counterexamples -/

/-- The safety order is not the standard Explicit order. -/
theorem safety_ne_explicit_order :
    ∃ a b : SafetyOrd Bool Bool Bool,
      a ≤ b ∧ ¬ (a.val ≤ b.val) :=
  Proofs.Relational.Outcome.safety_ne_explicit_order

/-- The safety order differs from catastrophic refinement. -/
theorem safety_ne_catastrophic_refinement :
    ∃ a b : SafetyOrd Bool Bool Bool,
      a ≤ b ∧ ¬ (a.val.results ⊆ b.val.results ∧ a.val.reasons ⊆ b.val.reasons) :=
  Proofs.Relational.Outcome.safety_ne_catastrophic_refinement

/-- Bind is not monotone in the safety order. The extra results an
implementation admits can reach continuations that introduce UB. -/
theorem bind_not_safety_monotone :
    ¬ ∀ (a b : MixedOutcome Empty Nat Unit)
        (k : Except Empty Nat → MixedOutcome Empty Bool Unit),
      (SafetyOrd.mk a ≤ SafetyOrd.mk b) →
      (∀ x, SafetyOrd.mk (k x) ≤ SafetyOrd.mk (k x)) →
      (SafetyOrd.mk (Explicit.bind a k) ≤ SafetyOrd.mk (Explicit.bind b k)) :=
  Proofs.Relational.Outcome.bind_not_safety_monotone

/-! ## Deterministic embedding -/

/-- Singleton embeddings are comparable in the safety order iff equal. -/
theorem detOk_safety_le_iff {v w : Value} :
    (SafetyOrd.mk (detOk (Error := Error) (Reason := Reason) v) ≤
     SafetyOrd.mk (detOk w)) ↔ v = w :=
  Proofs.Relational.Outcome.detOk_safety_le_iff

/-! ## Pointwise evaluator -/

theorem eval_safety_top {Stmt State : Type*} :
    ∀ (f : Eval Stmt State (SafetyOrd Error Value Reason)),
      Eval.le f (fun _ _ => ⊤) :=
  Proofs.Relational.Outcome.eval_safety_top

theorem eval_safety_bot {Stmt State : Type*} :
    ∀ (f : Eval Stmt State (SafetyOrd Error Value Reason)),
      Eval.le (fun _ _ => ⊥) f :=
  Proofs.Relational.Outcome.eval_safety_bot

theorem stateless_safety_top {Stmt : Type*} :
    ∀ (f : StatelessEval Stmt (SafetyOrd Error Value Reason)),
      StatelessEval.le f (fun _ => ⊤) :=
  Proofs.Relational.Outcome.stateless_safety_top

theorem stateless_safety_bot {Stmt : Type*} :
    ∀ (f : StatelessEval Stmt (SafetyOrd Error Value Reason)),
      StatelessEval.le (fun _ => ⊥) f :=
  Proofs.Relational.Outcome.stateless_safety_bot

/-! ## Unit-state isomorphism -/

/-- `unitStateEquiv` preserves order: `f ≤ g ↔ liftUnit f ≤ liftUnit g`. -/
theorem unitStateEquiv_orderIso {Stmt Outcome : Type*} [PartialOrder Outcome]
    (f g : StatelessEval Stmt Outcome) :
    (∀ s, f s ≤ g s) ↔ (∀ s (u : Unit), unitStateEquiv f s u ≤ unitStateEquiv g s u) :=
  Proofs.Relational.Outcome.unitStateEquiv_orderIso f g

/-- Projecting a `Unit`-state evaluator preserves order. -/
theorem projectUnit_le_iff {Stmt Outcome : Type*} [PartialOrder Outcome]
    (f g : Eval Stmt Unit Outcome) :
    (∀ s, Eval.projectUnit f s ≤ Eval.projectUnit g s) ↔
    (∀ s (u : Unit), f s u ≤ g s u) :=
  Proofs.Relational.Outcome.projectUnit_le_iff f g

/-- `projectUnit ∘ liftUnit = id`. -/
theorem projectUnit_liftUnit {Stmt Outcome : Type*} (f : StatelessEval Stmt Outcome) :
    Eval.projectUnit (StatelessEval.liftUnit f) = f :=
  Proofs.Relational.Outcome.projectUnit_liftUnit f

/-- `liftUnit ∘ projectUnit = id`. -/
theorem liftUnit_projectUnit {Stmt Outcome : Type*} (f : Eval Stmt Unit Outcome) :
    StatelessEval.liftUnit (Eval.projectUnit f) = f :=
  Proofs.Relational.Outcome.liftUnit_projectUnit f

/-! ## PureOutcome embedding -/

/-- `PureOutcome.toUB` is always safe. -/
theorem pureOutcome_toUB_safe (s : PureOutcome Value) :
    (PureOutcome.toUB (Reason := Reason) s).Safe :=
  Proofs.Relational.Outcome.pureOutcome_toUB_safe s

/-- `PureOutcome.toMixed` is always safe. -/
theorem pureOutcome_toMixed_safe (s : PureOutcome Value) :
    (PureOutcome.toMixed (Error := Error) (Reason := Reason) s).Safe :=
  Proofs.Relational.Outcome.pureOutcome_toMixed_safe s

/-! ## Flattening map laws -/

variable {α β : Type*}

/-- `mapTotal id = id`. -/
theorem mapTotal_id (sem : UBOutcome α Reason) :
    mapTotal id sem = sem :=
  Proofs.Relational.Outcome.mapTotal_id sem

/-- `mapTotal (g ∘ f) = mapTotal g ∘ mapTotal f`. -/
theorem mapTotal_comp {γ : Type*} (f : α → β) (g : β → γ) (sem : UBOutcome α Reason) :
    mapTotal g (mapTotal f sem) = mapTotal (g ∘ f) sem :=
  Proofs.Relational.Outcome.mapTotal_comp f g sem

/-- `mapTotal f` is monotone. -/
theorem mapTotal_monotone (f : α → β) :
    Monotone (mapTotal f (Reason := Reason)) :=
  Proofs.Relational.Outcome.mapTotal_monotone f

/-- `mapUBPartial Except.ok = id`. -/
theorem mapUBPartial_ok (sem : UBOutcome α Reason) :
    mapUBPartial Except.ok sem = sem :=
  Proofs.Relational.Outcome.mapUBPartial_ok sem

/-- `mapUBPartial f` is monotone. -/
theorem mapUBPartial_monotone (f : α → Except Reason β) :
    Monotone (mapUBPartial f (Reason := Reason)) :=
  Proofs.Relational.Outcome.mapUBPartial_monotone f

end Silmaril.Relational.Outcome
