module

public import Silmaril.Semantics.Relational.Outcome.Defs
public import Mathlib.Order.GaloisConnection.Basic

/-!
# Proofs for the outcome algebra

Galois connections between outcome conversions, lattice verification for the
safety order, deterministic embedding properties, and counterexamples for
unrestricted bind monotonicity in the mixed order.
-/

public section

namespace Silmaril.Proofs.Relational.Outcome

open Silmaril.Relational.Outcome
open Silmaril.Relational.UB

variable {Error Value Reason : Type*}

/-! ## Galois connections for UB ↔ Error conversions -/

/-- `eraseError` is monotone in the standard `Explicit` order. -/
theorem eraseError_monotone :
    Monotone (eraseError (Error := Error) (Value := Value) (Reason := Reason)) :=
  fun _ _ ⟨hr, hq⟩ =>
    ⟨fun _ hv => hr hv, hq⟩

/-- `UBOutcome.toMixed` is monotone in the standard `Explicit` order. -/
theorem toMixed_monotone :
    Monotone (UBOutcome.toMixed (Error := Error) (Value := Value) (Reason := Reason)) :=
  fun _ _ ⟨hr, hq⟩ =>
    ⟨Set.image_subset _ hr, hq⟩

/-- `eraseError ∘ toMixed = id`: erasing errors from an error-free mixed outcome
recovers the original UB outcome. -/
theorem eraseError_toMixed (sem : UBOutcome Value Reason) :
    eraseError (UBOutcome.toMixed (Error := Error) sem) = sem := by
  simp only [eraseError, UBOutcome.toMixed, Explicit.results, Explicit.reasons]
  exact Prod.ext (by
    ext v
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨_, hv, hinj⟩ => Except.ok.inj hinj ▸ hv,
           fun hv => ⟨v, hv, rfl⟩⟩) rfl

/-- `toMixed ∘ eraseError` on the results side is a subset of the original
results (errors are dropped). -/
theorem toMixed_eraseError_results_subset (sem : MixedOutcome Error Value Reason) :
    (UBOutcome.toMixed (eraseError sem)).results ⊆ sem.results := by
  intro x hx
  simp only [UBOutcome.toMixed, eraseError, Explicit.results, Set.mem_image,
    Set.mem_preimage] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  exact hv

/-- `toMixed (eraseError sem) ≤ sem` in the standard `Explicit` order. -/
theorem toMixed_eraseError_le (sem : MixedOutcome Error Value Reason) :
    UBOutcome.toMixed (eraseError sem) ≤ sem :=
  ⟨toMixed_eraseError_results_subset sem, le_refl _⟩

/-- `eraseError` and `toMixed` form a Galois connection in the standard
`Explicit` order: `toMixed sem ≤ spec ↔ sem ≤ eraseError spec`. -/
theorem toMixed_eraseError_gc :
    GaloisConnection
      (UBOutcome.toMixed (Error := Error) (Value := Value) (Reason := Reason))
      eraseError := by
  intro a b
  constructor
  · intro ⟨hr, hq⟩
    constructor
    · intro v hv
      have : Except.ok v ∈ b.results := hr (Set.mem_image_of_mem _ hv)
      exact this
    · exact hq
  · intro ⟨hr, hq⟩
    constructor
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact hr hv
    · exact hq

/-- `dropUB` is monotone in the standard `Explicit` order. -/
theorem dropUB_monotone :
    Monotone (dropUB (Error := Error) (Value := Value) (Reason := Reason)) :=
  fun _ _ ⟨hr, _⟩ => hr

/-- `dropUB ∘ ErrorSet.toMixed = id`. -/
theorem dropUB_errorSet_toMixed (s : Set (Except Error Value)) :
    dropUB (ErrorSet.toMixed (Reason := Reason) s) = s := rfl

/-- `ErrorSet.toMixed ∘ dropUB ≤ id` in the standard `Explicit` order. -/
theorem errorSet_toMixed_dropUB_le (sem : MixedOutcome Error Value Reason) :
    ErrorSet.toMixed (dropUB sem) ≤ sem :=
  ⟨le_refl _, Set.empty_subset _⟩

/-- `ErrorSet.toMixed` and `dropUB` form a Galois connection:
`ErrorSet.toMixed s ≤ spec ↔ s ⊆ dropUB spec`. -/
theorem errorSet_toMixed_dropUB_gc :
    GaloisConnection
      (ErrorSet.toMixed (Error := Error) (Value := Value) (Reason := Reason))
      dropUB := by
  intro s spec
  exact ⟨fun ⟨hr, _⟩ => hr, fun h => ⟨h, Set.empty_subset _⟩⟩

/-! ## collapseUBToError properties -/

/-- collapseUBToError of a safe model returns the original results. -/
theorem collapseUBToError_of_safe {ubError : Error}
    {sem : MixedOutcome Error Value Reason} (safe : sem.Safe) :
    collapseUBToError ubError sem = sem.results := by
  classical
  simp [collapseUBToError, safe]

/-- collapseUBToError of an unsafe model returns the singleton error. -/
theorem collapseUBToError_of_unsafe {ubError : Error}
    {sem : MixedOutcome Error Value Reason} (unsafe : ¬ sem.Safe) :
    collapseUBToError ubError sem = {Except.error ubError} := by
  classical
  simp [collapseUBToError, unsafe]

/-! ## liftErrorToUB properties -/

/-- liftErrorToUB on a safe model with no errors gives a safe result. -/
theorem liftErrorToUB_safe_of_no_errors {inject : Error → Reason}
    {sem : MixedOutcome Error Value Reason} (safe : sem.Safe)
    (noErr : ∀ e, Except.error e ∉ sem.results) :
    (liftErrorToUB inject sem).Safe := by
  simp only [liftErrorToUB, Explicit.Safe, Explicit.reasons]
  rw [safe]
  simp only [Set.empty_union]
  rw [Set.image_eq_empty]
  exact Set.eq_empty_of_forall_not_mem noErr

/-! ## Safety order: not behaviour inclusion, not catastrophic refinement -/

/-- The safety order is **not** the standard `Explicit` order.

Witness: `a = ({.ok true}, {true})` and `b = ({.ok true, .ok false}, ∅)`.
In the safety order `a ≤ b` (b has more results and fewer UB reasons).
In the standard Explicit order `a ≤ b` would need `a.reasons ⊆ b.reasons`
which is `{true} ⊆ ∅`, which fails. -/
theorem safety_ne_explicit_order :
    ∃ a b : SafetyOrd Bool Bool Bool,
      a ≤ b ∧ ¬ (a.val ≤ b.val) := by
  refine ⟨SafetyOrd.mk ({Except.ok true}, {true}),
          SafetyOrd.mk ({Except.ok true, Except.ok false}, ∅), ?_, ?_⟩
  · -- safety: a.results ⊆ b.results ∧ b.reasons ⊆ a.reasons
    exact ⟨Set.subset_union_left, Set.empty_subset _⟩
  · -- Explicit: a.reasons ⊆ b.reasons fails
    intro ⟨_, hr⟩
    have : true ∈ (∅ : Set Bool) := hr (Set.mem_singleton _)
    exact Set.not_mem_empty _ this

/-- The safety order differs from catastrophic refinement.
Catastrophic refinement has `impl.results ⊆ spec.results` (same direction
as safety on results) but no component that reverses the UB direction. -/
theorem safety_ne_catastrophic_refinement :
    ∃ a b : SafetyOrd Bool Bool Bool,
      a ≤ b ∧ ¬ (a.val.results ⊆ b.val.results ∧ a.val.reasons ⊆ b.val.reasons) := by
  refine ⟨SafetyOrd.mk ({Except.ok true}, {true}),
          SafetyOrd.mk ({Except.ok true, Except.ok false}, ∅), ?_, ?_⟩
  · exact ⟨Set.subset_union_left, Set.empty_subset _⟩
  · intro ⟨_, hr⟩
    have : true ∈ (∅ : Set Bool) := hr (Set.mem_singleton _)
    exact Set.not_mem_empty _ this

/-! ## Bind monotonicity counterexample -/

/-- Unrestricted bind is **not** monotone in the safety order.

Consider: `a ≤ₛ b` means `b` has more results and fewer UB reasons.
If `b` has an extra result `r`, the continuation `k r` may introduce UB,
making `bind b k` have *more* UB reasons than `bind a k`, violating
the safety order.

Concretely: let `a = ({.ok 0}, ∅)`, `b = ({.ok 0, .ok 1}, ∅)`,
`k (.ok 0) = ({.ok true}, ∅)`, `k (.ok 1) = (∅, {()})`.
Then `a ≤ₛ b` but `bind b k` has UB reason `()` while `bind a k` does not,
so `bind a k ≤ₛ bind b k` fails (the bind of the larger model has more UB).

**Condition for monotonicity**: bind is monotone in the safety order when
the continuation `k` is **safe** at every result that the larger model adds:
`∀ r ∈ b.results \ a.results, (k r).Safe`. This ensures the extra results
do not introduce new UB. -/
theorem bind_not_safety_monotone :
    ¬ ∀ (a b : MixedOutcome Empty Nat Unit)
        (k : Except Empty Nat → MixedOutcome Empty Bool Unit),
      (SafetyOrd.mk a ≤ SafetyOrd.mk b) →
      (∀ x, SafetyOrd.mk (k x) ≤ SafetyOrd.mk (k x)) →
      (SafetyOrd.mk (a.bind k) ≤ SafetyOrd.mk (b.bind k)) := by
  intro h
  let a : MixedOutcome Empty Nat Unit := ({Except.ok 0}, ∅)
  let b : MixedOutcome Empty Nat Unit := ({Except.ok 0, Except.ok 1}, ∅)
  let k : Except Empty Nat → MixedOutcome Empty Bool Unit := fun
    | .ok 0 => ({Except.ok true}, ∅)
    | .ok 1 => (∅, {()})
    | .ok (_ + 2) => (∅, ∅)
  have hab : SafetyOrd.mk a ≤ SafetyOrd.mk b :=
    ⟨Set.singleton_subset_iff.mpr (Set.mem_union_left _ (Set.mem_singleton _)),
     le_refl _⟩
  have hkk : ∀ x, SafetyOrd.mk (k x) ≤ SafetyOrd.mk (k x) :=
    fun _ => ⟨le_refl _, le_refl _⟩
  have hmono := h a b k hab hkk
  -- safety order: bind a k ≤ bind b k means (bind b k).reasons ⊆ (bind a k).reasons
  -- bind b k has reason () because .ok 1 ∈ b.results and k (.ok 1) has {()}
  -- bind a k has no reason () because .ok 1 ∉ a.results
  have hbad : () ∈ (b.bind k).reasons := by
    show () ∈ (∅ : Set Unit) ∪ ⋃ x ∈ ({Except.ok 0, Except.ok 1} : Set _), (k x).reasons
    apply Set.mem_union_right
    exact Set.mem_biUnion (Set.mem_union_right _ (Set.mem_singleton _))
      (Set.mem_singleton ())
  have hgood : () ∉ (a.bind k).reasons := by
    show () ∉ (∅ : Set Unit) ∪ ⋃ x ∈ ({Except.ok 0} : Set _), (k x).reasons
    intro hm
    rcases hm with hm | hm
    · exact Set.not_mem_empty _ hm
    · simp only [Set.mem_iUnion] at hm
      obtain ⟨x, hx, hxm⟩ := hm
      rw [Set.mem_singleton_iff] at hx
      subst hx
      -- k (.ok 0) = ({.ok true}, ∅), so reasons = ∅
      exact Set.not_mem_empty _ hxm
  exact hgood (hmono.2 hbad)

/-! ## Deterministic embedding preserves safety order -/

/-- The deterministic embedding `detOk` into the safety order is monotone
in a trivial sense: singletons are only comparable when equal. -/
theorem detOk_safety_le_iff {v w : Value} :
    (SafetyOrd.mk (detOk (Error := Error) (Reason := Reason) v) ≤
     SafetyOrd.mk (detOk w)) ↔ v = w := by
  rw [SafetyOrd.le_def]
  simp only [SafetyOrd.mk, SafetyOrd.val, detOk, Explicit.defined,
    Explicit.results, Explicit.reasons]
  constructor
  · intro ⟨hr, _⟩
    have hmem := hr (Set.mem_singleton _)
    exact Except.ok.inj (Set.mem_singleton_iff.mp hmem)
  · rintro rfl
    exact ⟨le_refl _, le_refl _⟩

/-! ## Pointwise evaluator lift preserves lattice structure -/

theorem eval_safety_top {Stmt State : Type*} :
    ∀ (f : Eval Stmt State (SafetyOrd Error Value Reason)),
      Eval.le f (fun _ _ => ⊤) := by
  intro f s σ
  exact le_top

theorem eval_safety_bot {Stmt State : Type*} :
    ∀ (f : Eval Stmt State (SafetyOrd Error Value Reason)),
      Eval.le (fun _ _ => ⊥) f := by
  intro f s σ
  exact bot_le

end Silmaril.Proofs.Relational.Outcome
