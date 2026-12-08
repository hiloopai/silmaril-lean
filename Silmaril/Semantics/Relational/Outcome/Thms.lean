module

public import Silmaril.Semantics.Relational.Outcome.Defs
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

* `errorSet_toMixed_dropUB_gc`: `ErrorSet.toMixed ⊣ dropUB`. Embedding a
  pure error set (no UB) is left adjoint to dropping UB reasons.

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
  reach continuations that introduce UB. Condition: the continuation
  must be safe at every result the larger model adds. Condition for monotonicity:
  the continuation must be safe at every result the larger model adds.

## Deterministic embedding

* `detOk_safety_le_iff`: singleton embeddings are comparable in the safety
  order exactly when equal.

## Pointwise evaluator lift

* `Eval.instPreorder`, `Eval.instPartialOrder`: the pointwise order on
  evaluators inherits the outcome order.
* `eval_safety_top`, `eval_safety_bot`: the constant-top and constant-bottom
  evaluators are the bounds.
-/

public section

namespace Silmaril.Relational.Outcome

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

theorem collapseUBToError_of_unsafe {ubError : Error}
    {sem : MixedOutcome Error Value Reason} (unsafe : ¬ sem.Safe) :
    collapseUBToError ubError sem = {Except.error ubError} :=
  Proofs.Relational.Outcome.collapseUBToError_of_unsafe unsafe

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
      (SafetyOrd.mk (a.bind k) ≤ SafetyOrd.mk (b.bind k)) :=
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

end Silmaril.Relational.Outcome
