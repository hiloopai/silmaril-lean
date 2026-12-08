module

public import Silmaril.Semantics.Relational.UB.Defs

/-!
# Outcome carriers for statement semantics

This module defines the outcome types for statement evaluation over states,
covering both read-only and writable evaluation, deterministic and
nondeterministic variants, and carriers that track ordinary error, undefined
behaviour (UB), or both.

## Design

An **outcome** records what can happen when a statement executes in a given
state. The existing `Silmaril.Relational.UB.Explicit` and `.Catastrophic`
types model *result sets with UB* for database queries. Here we specialise
and extend them for *statement* semantics where:

* **Read-only**: `Stmt → State → Outcome` (no state change, e.g. expression
  evaluation).
* **Writable**: `Stmt → State → Outcome (State × Value)` (state and a produced
  value).
* Errors are ordinary values in the result type (`Except Error Value`),
  distinct from UB.
* UB is modelled by the existing `Explicit`/`Catastrophic` machinery.
* An **empty** nondeterministic result set means no behaviour (stuck / blocked /
  divergence encoded externally), **not** error or UB.

## Carrier hierarchy

```
ErrorOutcome α          = Except Error α             -- deterministic, error only
UBOutcome α Reason      = Explicit α Reason           -- nondeterministic, UB only
MixedOutcome α Reason   = Explicit (Except Error α) Reason
                                                      -- both error and UB
CatOutcome α            = Catastrophic α              -- catastrophic UB
CatMixedOutcome α       = Catastrophic (Except Error α)
                                                      -- error + catastrophic UB
```

Deterministic variants embed as singletons into the nondeterministic ones.

## Conversions

* `dropUB` / `collapseUBToError`: forget or collapse UB reasons into an error.
* `eraseError` / `liftErrorToUB`: forget or lift errors into UB reasons.
* Galois connections proved in `Thms.lean`.

## Safety order

The **safety order** on `MixedOutcome`: more ordinary outcomes **and** fewer
UB reasons. This is a product of forward-inclusion on results and
reverse-inclusion on UB reasons:

  `a ≤ₛ b ↔ a.results ⊆ b.results ∧ b.reasons ⊆ a.reasons`

Going up means gaining behaviours and losing UB — "safer and more defined".
This is **not** the standard `Explicit` order (which is inclusion on both
components) and **not** conventional behaviour inclusion or catastrophic
refinement.
-/

@[expose] public section

namespace Silmaril.Relational.Outcome

/-! ### Single-outcome carriers -/

/-- A deterministic error-or-value outcome. -/
abbrev ErrorOutcome (Error Value : Type*) := Except Error Value

/-- A nondeterministic outcome set with explicit UB reasons.
Reuses `UB.Explicit`. -/
abbrev UBOutcome (Value Reason : Type*) := UB.Explicit Value Reason

/-- A nondeterministic outcome set carrying both ordinary errors and explicit UB.
Results are `Except Error Value`; UB reasons are separate. -/
abbrev MixedOutcome (Error Value Reason : Type*) :=
  UB.Explicit (Except Error Value) Reason

/-- A nondeterministic outcome set with catastrophic UB (collapsed reasons). -/
abbrev CatOutcome (Value : Type*) := UB.Catastrophic Value

/-- A nondeterministic outcome set with both errors and catastrophic UB. -/
abbrev CatMixedOutcome (Error Value : Type*) :=
  UB.Catastrophic (Except Error Value)

/-! ### Deterministic embedding -/

section Embedding

variable {Error Value Reason : Type*}

/-- Embed a deterministic error-or-value as a singleton defined outcome
with no UB. -/
def ErrorOutcome.toMixed (e : ErrorOutcome Error Value) : MixedOutcome Error Value Reason :=
  UB.Explicit.defined {e}

/-- Embed a single value as a defined nondeterministic UB outcome. -/
def det (v : Value) : UBOutcome Value Reason := UB.Explicit.defined {v}

/-- Embed a deterministic value as a defined mixed outcome (success, no UB). -/
def detOk (v : Value) : MixedOutcome Error Value Reason :=
  UB.Explicit.defined {Except.ok v}

/-- Embed a deterministic error as a defined mixed outcome (error, no UB). -/
def detErr (e : Error) : MixedOutcome Error Value Reason :=
  UB.Explicit.defined {Except.error e}

/-- Embed a single error-or-value as a singleton catastrophic outcome. -/
def ErrorOutcome.toCatMixed (e : ErrorOutcome Error Value) : CatMixedOutcome Error Value :=
  UB.Catastrophic.defined {e}

end Embedding

/-! ### Evaluator types -/

/-- Read-only evaluator: statement and state to an outcome, no state change.
Writable evaluators use the same shape with `Outcome := MixedOutcome Error (State × Value) Reason`
so that state changes are carried in the result type. -/
abbrev Eval (Stmt State Outcome : Type*) := Stmt → State → Outcome

/-! ### Conversions between error and UB carriers -/

section Conversions

variable {Error Value Reason : Type*}

/-- Drop UB: project away UB reasons, keeping only the ordinary result set.
This forgets all UB information. Pairs with `ErrorSet.toMixed` as a
Galois connection (`dropUB_toMixed_gc`). -/
def dropUB (sem : MixedOutcome Error Value Reason) : Set (Except Error Value) :=
  sem.results

/-- Collapse UB into error: if any UB reason is present, replace the entire
outcome with a single distinguished error. Otherwise keep the results.
Requires a chosen error value to represent "UB occurred".
Analogous to `UB.Explicit.collapse` but targets `Error` rather than `⊤`. -/
noncomputable def collapseUBToError (ubError : Error)
    (sem : MixedOutcome Error Value Reason) : Set (Except Error Value) := by
  classical
  exact if sem.Safe then sem.results else {Except.error ubError}

/-- Erase errors: project `Except Error Value` results to just the successful
values, discarding error outcomes. UB reasons are kept. -/
def eraseError (sem : MixedOutcome Error Value Reason) : UBOutcome Value Reason :=
  ({v | Except.ok v ∈ sem.results}, sem.reasons)

/-- Lift errors into UB: treat every error value in the result set as a fresh UB
reason. Requires an injection from errors to reasons. Keeps successful values
as results and adds error-derived reasons to the UB reason set. -/
def liftErrorToUB (inject : Error → Reason)
    (sem : MixedOutcome Error Value Reason) : UBOutcome Value Reason :=
  ({v | Except.ok v ∈ sem.results},
   sem.reasons ∪ inject '' {e | Except.error e ∈ sem.results})

/-- Inject a pure error-free UB outcome into the mixed carrier by wrapping
all results in `Except.ok`. Pairs with `eraseError` as a Galois connection
(`toMixed_eraseError_gc`). -/
def UBOutcome.toMixed (sem : UBOutcome Value Reason) :
    MixedOutcome Error Value Reason :=
  (Except.ok '' sem.results, sem.reasons)

/-- Inject a pure error outcome set (no UB) into the mixed carrier. -/
def ErrorSet.toMixed (s : Set (Except Error Value)) :
    MixedOutcome Error Value Reason :=
  UB.Explicit.defined s

end Conversions

/-! ### The safety order -/

/-- Newtype wrapper to give `MixedOutcome` the safety order instead of its
default product-inclusion order. -/
def SafetyOrd (Error Value Reason : Type*) :=
  MixedOutcome Error Value Reason

namespace SafetyOrd

variable {Error Value Reason : Type*}

/-- Wrap a mixed outcome in the safety-order newtype. -/
@[inline] def mk (sem : MixedOutcome Error Value Reason) : SafetyOrd Error Value Reason := sem

/-- Unwrap the safety-order newtype. -/
@[inline] def val (s : SafetyOrd Error Value Reason) : MixedOutcome Error Value Reason := s

/-- The safety order on outcomes: more ordinary outcomes and fewer UB reasons.

`a ≤ₛ b` iff `a.results ⊆ b.results` (b has *more* behaviours)
and `b.reasons ⊆ a.reasons` (b has *fewer* UB reasons).

Going up in this order means gaining behaviours and losing UB — "safer and
more defined". This is the product order of `(Set Result, ⊆)` and
`(Set Reason, ⊇)`.

This is a bounded lattice with:
* **Top** `(Set.univ, ∅)`: every result, no UB (safest and most defined).
* **Bottom** `(∅, Set.univ)`: no results, every UB reason.
* **Sup**: union of results, intersection of reasons.
* **Inf**: intersection of results, union of reasons. -/
instance instLattice : Lattice (SafetyOrd Error Value Reason) where
  le a b := a.val.results ⊆ b.val.results ∧ b.val.reasons ⊆ a.val.reasons
  le_refl a := ⟨le_refl _, le_refl _⟩
  le_trans a b c hab hbc := ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩
  le_antisymm a b hab hba := show a.val = b.val from
    Prod.ext (le_antisymm hab.1 hba.1) (le_antisymm hba.2 hab.2)
  sup a b := mk (a.val.results ∪ b.val.results, a.val.reasons ∩ b.val.reasons)
  le_sup_left a b := ⟨Set.subset_union_left, Set.inter_subset_left⟩
  le_sup_right a b := ⟨Set.subset_union_right, Set.inter_subset_right⟩
  sup_le a b c hac hbc := ⟨Set.union_subset hac.1 hbc.1, Set.subset_inter hac.2 hbc.2⟩
  inf a b := mk (a.val.results ∩ b.val.results, a.val.reasons ∪ b.val.reasons)
  inf_le_left a b := ⟨Set.inter_subset_left, Set.subset_union_left⟩
  inf_le_right a b := ⟨Set.inter_subset_right, Set.subset_union_right⟩
  le_inf a b c hab hac := ⟨Set.subset_inter hab.1 hac.1, Set.union_subset hab.2 hac.2⟩

instance instOrderTop : OrderTop (SafetyOrd Error Value Reason) where
  top := mk (Set.univ, ∅)
  le_top a := ⟨Set.subset_univ _, Set.empty_subset _⟩

instance instOrderBot : OrderBot (SafetyOrd Error Value Reason) where
  bot := mk (∅, Set.univ)
  bot_le a := ⟨Set.empty_subset _, Set.subset_univ _⟩

instance instBoundedOrder : BoundedOrder (SafetyOrd Error Value Reason) where
  __ := instOrderTop
  __ := instOrderBot

/-- The `LE` on `SafetyOrd` unfolds to the safety predicate. -/
theorem le_def (a b : SafetyOrd Error Value Reason) :
    a ≤ b ↔ a.val.results ⊆ b.val.results ∧ b.val.reasons ⊆ a.val.reasons :=
  Iff.rfl

end SafetyOrd

/-! ### Nondeterministic set operations for Galois connections -/

section NondeterministicOps

variable {α β Reason : Type*}

/-- Direct image of a UB outcome under a function on results. -/
def UBOutcome.mapResults (f : α → β) (sem : UBOutcome α Reason) : UBOutcome β Reason :=
  (f '' sem.results, sem.reasons)

/-- Inverse image (preimage / pullback) of a UB outcome under a function on
results. Left adjoint to the right adjoint `comapUniv`. -/
def UBOutcome.comap (f : α → β) (sem : UBOutcome β Reason) : UBOutcome α Reason :=
  (f ⁻¹' sem.results, sem.reasons)

/-- Universal inverse image (right adjoint to direct image on result sets):
`(Set.range f)ᶜ ∪ f ⁻¹' s`. Agrees with preimage when `f` is surjective;
adds out-of-range elements otherwise.

For sets, `Set.image f ⊣ this` is a Galois connection:
  `f '' s ⊆ t ↔ s ⊆ (range f)ᶜ ∪ f ⁻¹' t`. -/
def UBOutcome.comapUniv (f : α → β) (sem : UBOutcome β Reason) : UBOutcome α Reason :=
  ((Set.range f)ᶜ ∪ f ⁻¹' sem.results, sem.reasons)

end NondeterministicOps

/-! ### Distinguished outcomes -/

section Distinguished

variable {Value Reason : Type*}

/-- An empty nondeterministic result set with no UB: "stuck" or "no behaviour".
This is distinct from UB and from error. It is `⊥` in the standard
`Explicit` order. -/
def stuck : UBOutcome Value Reason := (∅, ∅)

/-- An empty result set with UB: undefined behaviour with no ordinary outcomes. -/
def ub (reason : Reason) : UBOutcome Value Reason := UB.Explicit.undefined reason

/-- Nondeterministic empty: the set of possible outcomes is literally empty,
and there is no UB. This is `⊥` in the standard Explicit order. -/
theorem stuck_eq_bot : (stuck : UBOutcome Value Reason) = ⊥ := rfl

end Distinguished

/-! ### Pointwise evaluator lift -/

section Pointwise

variable {Stmt State : Type*}

/-- Lift an order on outcomes to the pointwise order on evaluators:
`impl ≤ spec` iff `∀ s σ, impl s σ ≤ spec s σ`. -/
def Eval.le [LE Outcome] (impl spec : Eval Stmt State Outcome) : Prop :=
  ∀ s σ, impl s σ ≤ spec s σ

/-- The pointwise partial order on evaluators. -/
instance Eval.instPartialOrder [PartialOrder Outcome] :
    PartialOrder (Eval Stmt State Outcome) where
  le := Eval.le
  le_refl f s σ := le_refl _
  le_trans f g h fg gh s σ := le_trans (fg s σ) (gh s σ)
  le_antisymm f g fg gf := funext fun s => funext fun σ => le_antisymm (fg s σ) (gf s σ)

end Pointwise

end Silmaril.Relational.Outcome
