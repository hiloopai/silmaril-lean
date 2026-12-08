module

public import Silmaril.Semantics.Relational.Outcome.Defs
public import Silmaril.Semantics.Relational.UB.Bind.Defs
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
    ⟨Set.image_mono hr, hq⟩

/-- `eraseError ∘ toMixed = id`: erasing errors from an error-free mixed outcome
recovers the original UB outcome. -/
theorem eraseError_toMixed (sem : UBOutcome Value Reason) :
    eraseError (UBOutcome.toMixed (Error := Error) sem) = sem := by
  simp only [eraseError, UBOutcome.toMixed, Explicit.results, Explicit.reasons]
  exact Prod.ext (by
    ext v
    simp only [Set.mem_image]
    exact ⟨fun ⟨_, hv, hinj⟩ => Except.ok.inj hinj ▸ hv,
           fun hv => ⟨v, hv, rfl⟩⟩) rfl

/-- `toMixed ∘ eraseError` on the results side is a subset of the original
results (errors are dropped). -/
theorem toMixed_eraseError_results_subset (sem : MixedOutcome Error Value Reason) :
    (UBOutcome.toMixed (eraseError sem)).results ⊆ sem.results := by
  intro x hx
  simp only [UBOutcome.toMixed, eraseError, Explicit.results, Set.mem_image] at hx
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
theorem collapseUBToError_of_not_safe {ubError : Error}
    {sem : MixedOutcome Error Value Reason} (hunsafe : ¬ sem.Safe) :
    collapseUBToError ubError sem = {Except.error ubError} := by
  classical
  simp [collapseUBToError, hunsafe]

/-! ## liftErrorToUB properties -/

/-- liftErrorToUB on a safe model with no errors gives a safe result. -/
theorem liftErrorToUB_safe_of_no_errors {inject : Error → Reason}
    {sem : MixedOutcome Error Value Reason} (hsafe : sem.Safe)
    (noErr : ∀ e, Except.error e ∉ sem.results) :
    (liftErrorToUB inject sem).Safe := by
  have hempty : {e : Error | Except.error e ∈ sem.results} = ∅ :=
    Set.eq_empty_of_forall_not_mem noErr
  simp only [liftErrorToUB, Explicit.Safe, Explicit.reasons, hsafe,
    hempty, Set.image_empty, Set.empty_union]

/-- `liftErrorToUB inject` is monotone in the standard `Explicit` order. -/
theorem liftErrorToUB_monotone {inject : Error → Reason} :
    Monotone (liftErrorToUB inject (Error := Error) (Value := Value) (Reason := Reason)) :=
  fun _ _ ⟨hr, hq⟩ =>
    ⟨fun _ hv => hr hv,
     Set.union_subset_union hq (Set.image_mono (fun _ he => hr he))⟩

/-- `liftErrorToUB inject` retracts `UBOutcome.toMixed`: when there are no
error results to lift, the round trip is the identity. -/
theorem liftErrorToUB_toMixed {inject : Error → Reason} (sem : UBOutcome Value Reason) :
    liftErrorToUB inject (UBOutcome.toMixed (Error := Error) sem) = sem := by
  simp only [liftErrorToUB, UBOutcome.toMixed, Explicit.results, Explicit.reasons]
  refine Prod.ext ?_ ?_
  · -- results: {v | .ok v ∈ .ok '' sem.1} = sem.1
    ext v
    constructor
    · intro hv
      simp only [Set.mem_ofPred_eq, Set.mem_image] at hv
      obtain ⟨w, hw, hinj⟩ := hv
      exact Except.ok.inj hinj ▸ hw
    · intro hv
      show Except.ok v ∈ Except.ok '' sem.1
      exact Set.mem_image_of_mem _ hv
  · -- reasons: sem.2 ∪ inject '' {e | .error e ∈ .ok '' sem.1} = sem.2
    rw [Set.union_eq_left]
    rintro _ ⟨e, he, rfl⟩
    exfalso
    simp only [Set.mem_ofPred_eq, Set.mem_image] at he
    obtain ⟨_, _, habs⟩ := he
    cases habs

/-- `eraseError sem ≤ liftErrorToUB inject sem`: erasing errors discards the
error-derived UB reasons that lifting preserves. The results component is
identical; the difference is only in reasons. -/
theorem eraseError_le_liftErrorToUB {inject : Error → Reason}
    (sem : MixedOutcome Error Value Reason) :
    eraseError sem ≤ liftErrorToUB inject sem :=
  ⟨le_refl _, Set.subset_union_left⟩

/-! ## collapseUBToError: not monotone, retraction on safe inputs -/

/-- `collapseUBToError` is **not** monotone.

Witness: `a = ({.ok 0}, ∅)` (safe, results = {.ok 0}),
`b = ({.ok 0}, {()})` (unsafe, collapse = {.error e}).
`a ≤ b` in the standard Explicit order, but
`collapseUBToError e a = {.ok 0}` while
`collapseUBToError e b = {.error e}`, so `a`'s image is not ⊆ `b`'s. -/
theorem collapseUBToError_not_monotone :
    ¬ Monotone (fun sem => collapseUBToError (Error := Bool) (Value := Nat) (Reason := Unit)
      true sem) := by
  classical
  intro h
  let a : MixedOutcome Bool Nat Unit := ({Except.ok 0}, ∅)
  let b : MixedOutcome Bool Nat Unit := ({Except.ok 0}, {()})
  have hab : a ≤ b := ⟨le_refl _, Set.empty_subset _⟩
  have ha_safe : a.Safe := rfl
  have hb_unsafe : ¬ b.Safe := by
    intro h
    have : () ∈ (∅ : Set Unit) := h ▸ Set.mem_singleton ()
    contradiction
  have hca : collapseUBToError true a = ({Except.ok 0} : Set _) :=
    collapseUBToError_of_safe ha_safe
  have hcb : collapseUBToError true b = ({Except.error true} : Set _) :=
    collapseUBToError_of_not_safe hb_unsafe
  have hmono := h hab
  rw [hca, hcb] at hmono
  have : Except.ok 0 ∈ ({Except.error true} : Set (Except Bool Nat)) :=
    hmono (Set.mem_singleton _)
  simp at this

/-- `collapseUBToError` retracts `ErrorSet.toMixed` (which embeds with empty
UB reasons, hence is always safe). -/
theorem collapseUBToError_errorSet_toMixed (ubError : Error)
    (s : Set (Except Error Value)) :
    collapseUBToError (Reason := Reason) ubError (ErrorSet.toMixed s) = s := by
  classical
  have hsafe : (ErrorSet.toMixed (Reason := Reason) s).Safe := rfl
  exact collapseUBToError_of_safe hsafe

/-! ## Deterministic outcomes: not closed under joins -/

/-- The join of two distinct deterministic values is **not** deterministic.
The nondeterministic carrier is the free join-completion of deterministic
observations; singleton embeddings are atoms. -/
theorem detOk_sup_not_det :
    ∃ (v w : Nat), v ≠ w ∧
      ¬ ∃ x, detOk (Error := Bool) (Reason := Unit) v ⊔
              detOk (Error := Bool) (Reason := Unit) w =
              detOk (Error := Bool) (Reason := Unit) x := by
  refine ⟨0, 1, Nat.zero_ne_one, ?_⟩
  intro ⟨x, hx⟩
  -- The sup of two singletons {.ok 0} and {.ok 1} is {.ok 0, .ok 1}
  -- which has two elements, but detOk x = {.ok x} has one
  simp only [detOk, Explicit.defined] at hx
  -- hx : ({.ok 0} ∪ {.ok 1}, ∅ ∪ ∅) = ({.ok x}, ∅)
  have hresults : ({Except.ok 0} ∪ {Except.ok 1} : Set _) = {Except.ok x} :=
    congrArg Prod.fst hx
  have h0 : Except.ok 0 ∈ ({Except.ok x} : Set (Except Bool Nat)) :=
    hresults ▸ Set.mem_union_left _ (Set.mem_singleton _)
  have h1 : Except.ok 1 ∈ ({Except.ok x} : Set (Except Bool Nat)) :=
    hresults ▸ Set.mem_union_right _ (Set.mem_singleton _)
  have : (0 : Nat) = x := Except.ok.inj (Set.mem_singleton_iff.mp h0)
  have : (1 : Nat) = x := Except.ok.inj (Set.mem_singleton_iff.mp h1)
  omega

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
    contradiction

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
    contradiction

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
      (SafetyOrd.mk (Explicit.bind a k) ≤ SafetyOrd.mk (Explicit.bind b k)) := by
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
  have hbad : () ∈ (Explicit.bind b k).reasons := by
    show () ∈ (∅ : Set Unit) ∪ ⋃ x ∈ ({Except.ok 0, Except.ok 1} : Set _), (k x).reasons
    apply Set.mem_union_right
    exact Set.mem_biUnion (Set.mem_union_right _ (Set.mem_singleton _))
      (Set.mem_singleton ())
  have hgood : () ∉ (Explicit.bind a k).reasons := by
    show () ∉ (∅ : Set Unit) ∪ ⋃ x ∈ ({Except.ok 0} : Set _), (k x).reasons
    intro hm
    rcases hm with hm | hm
    · exact absurd hm id
    · simp only [Set.mem_iUnion] at hm
      obtain ⟨x, hx, hxm⟩ := hm
      rw [Set.mem_singleton_iff] at hx
      subst hx
      -- k (.ok 0) = ({.ok true}, ∅), so reasons = ∅
      exact absurd hxm id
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

/-! ## Unit-state isomorphism preserves order -/

/-- `unitStateEquiv` is an order isomorphism: stateless `f ≤ g` iff
`liftUnit f ≤ liftUnit g` pointwise. -/
theorem unitStateEquiv_orderIso {Stmt Outcome : Type*} [PartialOrder Outcome]
    (f g : StatelessEval Stmt Outcome) :
    (∀ s, f s ≤ g s) ↔ (∀ s (u : Unit), unitStateEquiv f s u ≤ unitStateEquiv g s u) := by
  constructor
  · intro h s ()
    exact h s
  · intro h s
    exact h s ()

/-- The inverse direction: projecting preserves order. -/
theorem projectUnit_le_iff {Stmt Outcome : Type*} [PartialOrder Outcome]
    (f g : Eval Stmt Unit Outcome) :
    (∀ s, Eval.projectUnit f s ≤ Eval.projectUnit g s) ↔
    (∀ s (u : Unit), f s u ≤ g s u) := by
  constructor
  · intro h s ()
    exact h s
  · intro h s
    exact h s ()

/-- Round trip: `projectUnit ∘ liftUnit = id`. -/
theorem projectUnit_liftUnit {Stmt Outcome : Type*} (f : StatelessEval Stmt Outcome) :
    Eval.projectUnit (StatelessEval.liftUnit f) = f := rfl

/-- Round trip: `liftUnit ∘ projectUnit = id`. -/
theorem liftUnit_projectUnit {Stmt Outcome : Type*} (f : Eval Stmt Unit Outcome) :
    StatelessEval.liftUnit (Eval.projectUnit f) = f :=
  funext fun _ => funext fun () => rfl

/-! ## PureOutcome embedding -/

/-- `PureOutcome.toUB` is monotone (set inclusion on results, empty reasons). -/
theorem pureOutcome_toUB_monotone :
    Monotone (PureOutcome.toUB (Value := Value) (Reason := Reason)) :=
  fun _ _ h => ⟨h, le_refl _⟩

/-- `PureOutcome.toUB s` is always safe. -/
theorem pureOutcome_toUB_safe (s : PureOutcome Value) :
    (PureOutcome.toUB (Reason := Reason) s).Safe := rfl

/-- `PureOutcome.toMixed s` is always safe. -/
theorem pureOutcome_toMixed_safe (s : PureOutcome Value) :
    (PureOutcome.toMixed (Error := Error) (Reason := Reason) s).Safe := rfl

/-! ## mapTotal laws -/

variable {α β : Type*}

/-- `mapTotal id = id`. -/
theorem mapTotal_id (sem : UBOutcome α Reason) :
    mapTotal id sem = sem := by
  simp only [mapTotal, Set.image_id, Prod.mk.eta]

/-- `mapTotal g ∘ mapTotal f = mapTotal (g ∘ f)`. -/
theorem mapTotal_comp {γ : Type*} (f : α → β) (g : β → γ) (sem : UBOutcome α Reason) :
    mapTotal g (mapTotal f sem) = mapTotal (g ∘ f) sem := by
  simp only [mapTotal, Set.image_image, Function.comp_def]

/-- `mapTotal` is monotone in the standard `Explicit` order. -/
theorem mapTotal_monotone (f : α → β) :
    Monotone (mapTotal f (Reason := Reason)) :=
  fun _ _ ⟨hr, hq⟩ => ⟨Set.image_mono hr, hq⟩

/-! ## mapUBPartial laws -/

/-- `mapUBPartial Except.ok = id` (the pure injection does not introduce UB). -/
theorem mapUBPartial_ok (sem : UBOutcome α Reason) :
    mapUBPartial Except.ok sem = sem := by
  simp only [mapUBPartial]
  exact Prod.ext (by
    ext b
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, ha, hinj⟩ => Except.ok.inj hinj ▸ ha,
           fun hb => ⟨b, hb, rfl⟩⟩)
    (by simp only [Set.eq_empty_iff_forall_notMem]; intro _ ⟨_, _, habs⟩; cases habs)

/-- `mapUBPartial` is monotone in the standard `Explicit` order when the
function is fixed. -/
theorem mapUBPartial_monotone (f : α → Except Reason β) :
    Monotone (mapUBPartial f (Reason := Reason)) :=
  fun _ _ ⟨hr, hq⟩ =>
    ⟨fun _ ⟨a, ha, hf⟩ => ⟨a, hr ha, hf⟩,
     Set.union_subset_union hq (fun _ ⟨a, ha, hf⟩ => ⟨a, hr ha, hf⟩)⟩

/-! ## Stateless evaluator pointwise lattice bounds -/

theorem stateless_safety_top {Stmt : Type*} :
    ∀ (f : StatelessEval Stmt (SafetyOrd Error Value Reason)),
      StatelessEval.le f (fun _ => ⊤) := by
  intro f s
  exact le_top

theorem stateless_safety_bot {Stmt : Type*} :
    ∀ (f : StatelessEval Stmt (SafetyOrd Error Value Reason)),
      StatelessEval.le (fun _ => ⊥) f := by
  intro f s
  exact bot_le

end Silmaril.Proofs.Relational.Outcome
