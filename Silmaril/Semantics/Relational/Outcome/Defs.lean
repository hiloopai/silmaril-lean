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

/-! ### Deterministic embedding

Deterministic (singleton) outcomes embed into the nondeterministic carriers
via `detOk`, `detErr`, `det` and `ErrorOutcome.toMixed`. The nondeterministic
carrier's lattice is their free join-completion: the join of two distinct
deterministic observations is a two-element set, which is **not** itself
deterministic. See `detOk_sup_not_det` for the formal statement.

Singleton embeddings are comparable in the safety order exactly when equal
(`detOk_safety_le_iff`). -/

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

/-! ### Pure-success carrier -/

/-- A nondeterministic outcome set with no errors and no UB: just a set of
values.  This is `Explicit Value Empty` (or equivalently `Set Value × Set Empty`,
where the reason set is always empty).  It embeds into every other carrier. -/
abbrev PureOutcome (Value : Type*) := Set Value

section PureOutcome

variable {Error Value Reason : Type*}

/-- Embed a pure-success set into the UB outcome carrier (no UB reasons). -/
def PureOutcome.toUB (s : PureOutcome Value) : UBOutcome Value Reason :=
  UB.Explicit.defined s

/-- Embed a pure-success set into the mixed carrier (no errors, no UB). -/
def PureOutcome.toMixed (s : PureOutcome Value) : MixedOutcome Error Value Reason :=
  UB.Explicit.defined (Except.ok '' s)

/-- Embed a single value as a pure-success singleton. -/
def PureOutcome.pure (v : Value) : PureOutcome Value := {v}

/-- A deterministic value as a pure outcome. -/
def detPure (v : Value) : PureOutcome Value := {v}

end PureOutcome

/-! ### Evaluator types -/

/-- Stateless evaluator: statement to an outcome, no state parameter.
For deterministic error-only: `StatelessEval Stmt (ErrorOutcome Error Value)`.
For nondeterministic with UB: `StatelessEval Stmt (MixedOutcome Error Value Reason)`.
For pure success: `StatelessEval Stmt (PureOutcome Value)`. -/
abbrev StatelessEval (Stmt Outcome : Type*) := Stmt → Outcome

/-- Stateful evaluator: statement and state to an outcome.
Writable evaluators use `Outcome := MixedOutcome Error (State × Value) Reason`
so that state changes are carried in the result type. -/
abbrev Eval (Stmt State Outcome : Type*) := Stmt → State → Outcome

/-! ### Conversions between error and UB carriers -/

section Conversions

variable {Error Value Reason : Type*}

/-- Drop UB: project away UB reasons, keeping only the ordinary result set.
This forgets all UB information. Right adjoint of `ErrorSet.toMixed`:
`ErrorSet.toMixed ⊣ dropUB` (`errorSet_toMixed_dropUB_gc`). -/
def dropUB (sem : MixedOutcome Error Value Reason) : Set (Except Error Value) :=
  sem.results

/-- Collapse UB into error: if any UB reason is present, replace the entire
outcome with a single distinguished error. Otherwise keep the results.
Requires a chosen error value to represent "UB occurred".
Analogous to `UB.Explicit.collapse` but targets `Error` rather than `⊤`.

**Not** monotone (`collapseUBToError_not_monotone`): adding a UB reason to
a model with results replaces all results with the single error, so a
larger model in the standard order can produce a smaller collapsed set.

Retracts `ErrorSet.toMixed` on safe inputs:
`collapseUBToError e (ErrorSet.toMixed s) = s` (`collapseUBToError_errorSet_toMixed`).
On safe inputs agrees with `dropUB`: `collapseUBToError_of_safe`.
Does **not** form a Galois connection with any embedding because it is not
monotone. -/
noncomputable def collapseUBToError (ubError : Error)
    (sem : MixedOutcome Error Value Reason) : Set (Except Error Value) := by
  classical
  exact if sem.Safe then sem.results else {Except.error ubError}

/-- Erase errors: project `Except Error Value` results to just the successful
values, discarding error outcomes. UB reasons are kept.
Right adjoint of `UBOutcome.toMixed`: `UBOutcome.toMixed ⊣ eraseError`
(`toMixed_eraseError_gc`). -/
def eraseError (sem : MixedOutcome Error Value Reason) : UBOutcome Value Reason :=
  ({v | Except.ok v ∈ sem.results}, sem.reasons)

/-- Lift errors into UB: treat every error value in the result set as a fresh UB
reason. Requires an injection from errors to reasons. Keeps successful values
as results and adds error-derived reasons to the UB reason set.

Monotone in the standard Explicit order (`liftErrorToUB_monotone`).
Retracts `UBOutcome.toMixed`: `liftErrorToUB inject (UBOutcome.toMixed sem) = sem`
(`liftErrorToUB_toMixed`), since toMixed introduces no errors to lift.
Strictly above `eraseError`: `eraseError sem ≤ liftErrorToUB inject sem`
(`eraseError_le_liftErrorToUB`) — erasing discards the error reasons that
lifting preserves.

Does **not** form a Galois connection with `UBOutcome.toMixed` in either
direction: in the `toMixed ⊣ liftErrorToUB` direction, the round trip
`liftErrorToUB inject (UBOutcome.toMixed b) = b` holds but the counit
`UBOutcome.toMixed (liftErrorToUB inject a) ≤ a` requires `a` to have no
error results. -/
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

/-! ### Unit-state lift and projection -/

section UnitState

variable {Stmt : Type*}

/-- Lift a stateless evaluator to a stateful one over `Unit` state. -/
def StatelessEval.liftUnit (f : StatelessEval Stmt Outcome) : Eval Stmt Unit Outcome :=
  fun s () => f s

/-- Project a `Unit`-state evaluator to a stateless one. -/
def Eval.projectUnit (f : Eval Stmt Unit Outcome) : StatelessEval Stmt Outcome :=
  fun s => f s ()

/-- The equivalence between stateless evaluators and Unit-state evaluators.
This is a type isomorphism: `(Stmt → Outcome) ≃ (Stmt → Unit → Outcome)`. -/
def unitStateEquiv : StatelessEval Stmt Outcome ≃ Eval Stmt Unit Outcome where
  toFun := StatelessEval.liftUnit
  invFun := Eval.projectUnit
  left_inv _ := rfl
  right_inv f := funext fun s => funext fun () => rfl

end UnitState

/-! ### Pointwise evaluator lift -/

section Pointwise

variable {Stmt State : Type*}

/-- Lift an order on outcomes to the pointwise order on evaluators:
`impl ≤ spec` iff `∀ s σ, impl s σ ≤ spec s σ`. -/
def Eval.le [LE Outcome] (impl spec : Eval Stmt State Outcome) : Prop :=
  ∀ s σ, impl s σ ≤ spec s σ

/-- The pointwise partial order on stateful evaluators. -/
instance Eval.instPartialOrder [PartialOrder Outcome] :
    PartialOrder (Eval Stmt State Outcome) where
  le := Eval.le
  le_refl f s σ := le_refl _
  le_trans f g h fg gh s σ := le_trans (fg s σ) (gh s σ)
  le_antisymm f g fg gf := funext fun s => funext fun σ => le_antisymm (fg s σ) (gf s σ)

/-- The pointwise order on stateless evaluators:
`impl ≤ spec` iff `∀ s, impl s ≤ spec s`. -/
def StatelessEval.le [LE Outcome] (impl spec : StatelessEval Stmt Outcome) : Prop :=
  ∀ s, impl s ≤ spec s

/-- The pointwise partial order on stateless evaluators. -/
instance StatelessEval.instPartialOrder [PartialOrder Outcome] :
    PartialOrder (StatelessEval Stmt Outcome) where
  le := StatelessEval.le
  le_refl f s := le_refl _
  le_trans f g h fg gh s := le_trans (fg s) (gh s)
  le_antisymm f g fg gf := funext fun s => le_antisymm (fg s) (gf s)

end Pointwise

/-! ### Flattening maps for total and UB-partial input/output -/

section Flattening

variable {α β Error Reason : Type*}

/-- Apply a total function to every result in a UB outcome (direct image on the
result set, reasons unchanged). This is the covariant functorial action.

For the category worker: this is the arrow action of a total morphism
`f : α → β` on outcome objects. It composes: `mapTotal g ∘ mapTotal f = mapTotal (g ∘ f)`. -/
def mapTotal (f : α → β) (sem : UBOutcome α Reason) : UBOutcome β Reason :=
  (f '' sem.results, sem.reasons)

/-- Apply a total function to both components of a mixed outcome. -/
def mapTotalMixed (f : α → β) (sem : MixedOutcome Error α Reason) :
    MixedOutcome Error β Reason :=
  (Except.map f '' sem.results, sem.reasons)

/-- Apply a UB-partial function to results: the function may succeed (returning
a value) or trigger UB (returning a reason). The result merges the
outcome's existing UB reasons with reasons from failed applications, and
keeps only successful results.

For the category worker: this is the Kleisli arrow action for the UB monad,
used to compose a morphism `f : α → Except-UB β` through an outcome carrier. -/
def mapUBPartial (f : α → Except Reason β) (sem : UBOutcome α Reason) :
    UBOutcome β Reason :=
  ({b | ∃ a ∈ sem.results, f a = Except.ok b},
   sem.reasons ∪ {r | ∃ a ∈ sem.results, f a = Except.error r})

/-- Apply a UB-partial function to the value component of a mixed outcome,
leaving errors untouched. -/
def mapUBPartialMixed (f : α → Except Reason β) (sem : MixedOutcome Error α Reason) :
    MixedOutcome Error β Reason :=
  ({ev | ∃ x ∈ sem.results, match x with
    | .ok a => match f a with
      | .ok b => ev = Except.ok b
      | .error _ => False
    | .error e => ev = Except.error e},
   sem.reasons ∪ {r | ∃ x ∈ sem.results, match x with
    | .ok a => f a = Except.error r
    | .error _ => False})

/-- Apply a total input transformation (contravariant) to a stateless evaluator.
Composes with `mapTotal` on the output side. -/
def StatelessEval.mapInput (f : β → α) (ev : StatelessEval α Outcome) :
    StatelessEval β Outcome :=
  fun b => ev (f b)

/-- Apply a total output transformation (covariant) to a stateless evaluator. -/
def StatelessEval.mapOutput [LE Outcome₂] (f : Outcome → Outcome₂)
    (ev : StatelessEval Stmt Outcome) : StatelessEval Stmt Outcome₂ :=
  fun s => f (ev s)

/-- Apply a total input transformation to a stateful evaluator. -/
def Eval.mapStmt (f : β → α) (ev : Eval α State Outcome) :
    Eval β State Outcome :=
  fun b σ => ev (f b) σ

/-- Apply a total output transformation to a stateful evaluator. -/
def Eval.mapOutcome (f : Outcome → Outcome₂) (ev : Eval Stmt State Outcome) :
    Eval Stmt State Outcome₂ :=
  fun s σ => f (ev s σ)

end Flattening

end Silmaril.Relational.Outcome
