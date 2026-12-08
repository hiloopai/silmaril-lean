module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Effect Observers over Monads

An **effect observer** `eff : ∀ {α}, m α → E` measures computations by their
effects in a complete lattice `E`. The two bind laws give a *sandwich*:

  eff(x >>= f) ≤ eff x ⊔ ⨆ a, eff (f a)      -- join-upper (lax direction)
  eff x ⊓ ⨅ a, eff (f a) ≤ eff(x >>= f)       -- meet-lower (op-lax direction)

These are **not** an equality in general; they establish that `eff(x >>= f)`
lies in the interval `[eff x ⊓ ⨅ a eff(f a),  eff x ⊔ ⨆ a eff(f a)]`.

## Connection to conventional lax and graded monads

A **lax monoidal functor** between monoidal categories gives one direction of
the sandwich (conventionally upper/join) as a natural transformation into the
monoidal product, without requiring equality. Here we pair both a lax direction
(`join_upper`) and an op-lax direction (`meet_lower`) over the same complete
lattice, symmetrising the construction.

A **graded monad** `m : E → Type → Type` indexed by a monoid `(E, ·)` satisfies
  `bind : m e₁ α → (α → m e₂ β) → m (e₁ · e₂) β`
— an *equality* of grades. Our sandwich relaxes equality in both directions:
the effect of a bind is not forced to equal `e₁ · e₂`, but only to lie in
the interval above. When `E` is trivial (one element), every law holds for free.
When `E = {⊥, ⊤}` with `⊔ = ∨`, one recovers a form of the lax/op-lax
precondition laws familiar from weakest-precondition calculi.

## Separation of maps and laws

Observer *maps* (`EffectMap`, `ValsMap`, `ExtendedValsMap`) carry only the
measurement function, no laws. Law structures are separate and optional.
This allows:
- Stating theorems about an observer map before knowing whether it satisfies laws.
- Imposing only one direction of the sandwich (e.g., only `join_upper`).
- Combining the observer with a vals map for the strengthened reachable laws.
-/

@[expose] public section

namespace Silmaril.Effects

universe u v w

/-! ## Effect observer maps and laws -/

section

/-- An **effect map**: measures computations of `m` in a type `E`.
No laws are imposed; use `JoinUpperObserver`, `MeetLowerObserver`, or
`EffectObserver` to add bind laws. -/
structure EffectMap (m : Type u → Type v) (E : Type w) where
  /-- The effect of a computation. -/
  eff : ∀ {α : Type u}, m α → E

/-- The **join-upper (lax) law**: binding does not exceed the join of the
argument's effect with the supremum over *all possible* continuation effects.

This is the analogue of the lax monoidal strength: `eff(x >>= f)` is bounded
above by `eff x ⊔ ⨆ a, eff (f a)`.  It does *not* give a lower bound. -/
structure JoinUpperObserver (m : Type u → Type v) (E : Type w)
    [CompleteLattice E] [Bind m] extends EffectMap m E where
  /-- `eff(x >>= f) ≤ eff x ⊔ ⨆ a, eff (f a)` -/
  join_upper : ∀ {α β : Type u} (x : m α) (f : α → m β),
    eff (x >>= f) ≤ eff x ⊔ ⨆ a, eff (f a)

/-- The **meet-lower (op-lax) law**: binding is at least the meet of the
argument's effect with the infimum over *all possible* continuation effects.

This is the analogue of the op-lax monoidal strength. It does *not* give an
upper bound. -/
structure MeetLowerObserver (m : Type u → Type v) (E : Type w)
    [CompleteLattice E] [Bind m] extends EffectMap m E where
  /-- `eff x ⊓ ⨅ a, eff (f a) ≤ eff(x >>= f)` -/
  meet_lower : ∀ {α β : Type u} (x : m α) (f : α → m β),
    eff x ⊓ ⨅ a, eff (f a) ≤ eff (x >>= f)

/-- An **effect observer**: an effect map satisfying both the join-upper and
meet-lower laws. The two laws form a *sandwich*: `eff(x >>= f)` lies in the
interval between `eff x ⊓ ⨅ a eff(f a)` and `eff x ⊔ ⨆ a eff(f a)`, but
equality is not forced in either direction. -/
structure EffectObserver (m : Type u → Type v) (E : Type w)
    [CompleteLattice E] [Bind m] extends JoinUpperObserver m E, MeetLowerObserver m E

end

/-! ## Nondeterminism observer maps and laws -/

section

variable {m : Type u → Type u}

/-- A **vals map**: extracts the set of reachable values from a computation.
No laws are imposed; see `UnionUpperObserver`, `InterLowerNonemptyObserver`,
and `ValsObserver` for the bind laws. -/
structure ValsMap (m : Type u → Type u) where
  /-- The set of reachable values of a computation. -/
  vals : ∀ {α : Type u}, m α → Set α

/-- The **union-upper law**: the reachable outputs of `x >>= f` are contained
in the union of `vals (f a)` over all reachable `a ∈ vals x`.

Equality `vals(x >>= f) = ⋃ a ∈ vals x, vals(f a)` holds for the powerset monad
(`SetM`), but only the upper inclusion is required here. -/
structure UnionUpperObserver (m : Type u → Type u) [Bind m]
    extends ValsMap m where
  /-- `vals (x >>= f) ⊆ ⋃ a ∈ vals x, vals (f a)` -/
  union_upper : ∀ {α β : Type u} (x : m α) (f : α → m β),
    vals (x >>= f) ⊆ ⋃ a ∈ vals x, vals (f a)

/-!
### Empty support and the guarded lower law

**Problem**: the literal unguarded lower law
  `⋂ a ∈ vals x, vals (f a) ⊆ vals(x >>= f)`
is pathological when `vals x = ∅`. An empty-indexed intersection over sets is
`Set.univ` by convention (`Set.biInter_empty = Set.univ`). Combined with the
upper law `vals(x >>= f) ⊆ ⋃ a ∈ ∅, vals(f a) = ∅`, both laws together force
`Set.univ ⊆ ∅`, which is false for any nonempty target type `β`.

**Solution**: impose the lower law only when `vals x` is nonempty
(`InterLowerNonemptyObserver`). We also expose `InterLowerObserver` (unguarded)
for completeness. The unguarded form unconditionally implies the guarded form
(`interLowerObserver_implies_nonempty`). The converse holds only under the
hypothesis that the observer's support is always nonempty — without that
hypothesis the two forms are not equivalent. See `Thms.lean`.
-/

/-- The **guarded intersection lower law**: when `vals x` is nonempty, the
intersection of reachable sets of all continuations is included in `vals(x >>= f)`.

This is the safe form of the lower bound; see the note above about empty support. -/
structure InterLowerNonemptyObserver (m : Type u → Type u) [Bind m]
    extends ValsMap m where
  /-- `(vals x).Nonempty → ⋂ a ∈ vals x, vals (f a) ⊆ vals(x >>= f)` -/
  inter_lower_nonempty : ∀ {α β : Type u} (x : m α) (f : α → m β),
    (vals x).Nonempty → ⋂ a ∈ vals x, vals (f a) ⊆ vals (x >>= f)

/-- The **unguarded intersection lower law**: `⋂ a ∈ vals x, vals (f a) ⊆ vals(x >>= f)`.

Caution: when `vals x = ∅` the left side is `Set.univ` by convention, so this
law can only be satisfied when `vals(x >>= f) = Set.univ` as well. The unguarded
form is stated here for reference; the guarded `InterLowerNonemptyObserver` is the
recommended form for general use. -/
structure InterLowerObserver (m : Type u → Type u) [Bind m]
    extends ValsMap m where
  /-- `⋂ a ∈ vals x, vals (f a) ⊆ vals(x >>= f)` (unguarded; see note above) -/
  inter_lower : ∀ {α β : Type u} (x : m α) (f : α → m β),
    ⋂ a ∈ vals x, vals (f a) ⊆ vals (x >>= f)

/-- A **vals observer**: a vals map satisfying both the union-upper law and the
*guarded* intersection lower law. Together these say `vals(x >>= f)` is squeezed
between the intersection and the union of `vals(f a)` over reachable `a`. -/
structure ValsObserver (m : Type u → Type u) [Bind m]
    extends UnionUpperObserver m, InterLowerNonemptyObserver m

end

/-! ## Extended vals observer with terminal/infinite outcomes -/

section

/-- An **extended vals map**: extracts outcomes from a computation in `m`,
where `Sum.inl a` tags a **normal result** (the continuation `f a` will be run)
and `Sum.inr i` tags a **terminal or infinite outcome** that propagates unchanged
through bind.

`I` is a *token type* for terminal/infinite outcomes; it distinguishes outcomes
that do not feed into continuations from normal results. It does **not** represent
actual infinite internal traces — the distinction is semantic (the outcome is
terminal/non-continuing), not about whether a computation runs finitely.

**Extracting support and rights**: use `finiteSupport` and `persistentRights` to
project the two components. These functions are explicitly typed for clarity. -/
structure ExtendedValsMap (m : Type u → Type u) (I : Type u) where
  /-- The extended set of outcomes. -/
  extVals : ∀ {α : Type u}, m α → Set (α ⊕ I)

/-- The **finite (normal) support**: normal result values `a` such that
`Sum.inl a ∈ extVals x`. These are the values that run the continuation in a bind. -/
def ExtendedValsMap.finiteSupport {m : Type u → Type u} {I : Type u}
    (obs : ExtendedValsMap m I) {α : Type u} (x : m α) : Set α :=
  {a | Sum.inl a ∈ obs.extVals x}

/-- The **persistent rights**: terminal/infinite outcome tokens `i` such that
`Sum.inr i ∈ extVals x`. These propagate unchanged through bind. -/
def ExtendedValsMap.persistentRights {m : Type u → Type u} {I : Type u}
    (obs : ExtendedValsMap m I) {α : Type u} (x : m α) : Set I :=
  {i | Sum.inr i ∈ obs.extVals x}

/-- The **extended union-upper law**: `extVals(x >>= f)` is contained in the
union of `extVals(f a)` over normal outcomes `a ∈ finiteSupport(x)`, together
with the persistent rights of `x` lifted to the sum type.

Normal outcomes run the continuation: each `Sum.inl b ∈ extVals(x >>= f)` comes
from some reachable `a ∈ finiteSupport(x)` with `Sum.inl b ∈ extVals(f a)`.
New right-tags seen through reachable branches are also captured: if
`Sum.inr i ∈ extVals(f a)` for some `a ∈ finiteSupport(x)`, it appears in the union.
Persistent rights of `x` are unioned in directly. -/
structure ExtendedUnionUpperObserver (m : Type u → Type u) (I : Type u) [Bind m]
    extends ExtendedValsMap m I where
  /-- Extended union-upper law. -/
  extended_union_upper : ∀ {α β : Type u} (x : m α) (f : α → m β),
    extVals (x >>= f) ⊆
      (⋃ a ∈ {a | Sum.inl a ∈ extVals x}, extVals (f a)) ∪
      (Sum.inr '' {i | Sum.inr i ∈ extVals x})

/-- The **persistence law**: if `Sum.inr i ∈ extVals x`, then `Sum.inr i ∈ extVals(x >>= f)`
for every continuation `f`. Terminal/infinite outcomes, once reachable, remain
reachable through bind. -/
structure PersistenceObserver (m : Type u → Type u) (I : Type u) [Bind m]
    extends ExtendedValsMap m I where
  persistence : ∀ {α β : Type u} (x : m α) (f : α → m β) (i : I),
    Sum.inr i ∈ extVals x → Sum.inr i ∈ extVals (x >>= f)

/-- An **extended vals observer**: extended map satisfying both the extended
union-upper law and the persistence law. -/
structure ExtendedValsObserver (m : Type u → Type u) (I : Type u) [Bind m]
    extends ExtendedUnionUpperObserver m I, PersistenceObserver m I

/-!
### Extended guarded intersection lower law

The persistence law (`PersistenceObserver`) already guarantees that
  `Sum.inr '' persistentRights x ⊆ extVals(x >>= f)`.

The **extended guarded intersection lower law** strengthens this: when `finiteSupport x`
is nonempty, the full set of normal outcomes also carries a lower bound via their
common continuation outcomes:

  `(finiteSupport x).Nonempty →`
  `(⋂ a ∈ finiteSupport x, extVals(f a)) ∪ Sum.inr '' persistentRights x ⊆ extVals(x >>= f)`

The two clauses say:
- **Persistent rights** (`Sum.inr '' persistentRights x`): inherited terminal outcomes are
  always in the bind (covered by persistence).
- **Reachable intersection** (`⋂ a ∈ finiteSupport x, extVals(f a)`): any outcome present in
  *every* reachable continuation is also in the bind.  This requires at least one reachable
  normal result to exist so the intersection is not `Set.univ`.

When `finiteSupport x = ∅` only the persistence clause applies and the law degenerates to
`Sum.inr '' persistentRights x ⊆ extVals(x >>= f)`, which is exactly `PersistenceObserver`.
-/

/-- The **extended guarded intersection lower law**: when `finiteSupport x` is nonempty,
the common outcomes of all reachable continuations, unioned with the inherited terminal
outcomes, is a lower bound on `extVals(x >>= f)`. -/
structure ExtendedInterLowerObserver (m : Type u → Type u) (I : Type u) [Bind m]
    extends ExtendedValsMap m I where
  /-- When `finiteSupport x` is nonempty:
    `(⋂ a ∈ finiteSupport x, extVals(f a)) ∪ Sum.inr '' persistentRights x ⊆ extVals(x >>= f)` -/
  extended_inter_lower : ∀ {α β : Type u} (x : m α) (f : α → m β),
    ({a : α | Sum.inl a ∈ extVals x}).Nonempty →
    (⋂ a ∈ {a : α | Sum.inl a ∈ extVals x}, extVals (f a)) ∪
      (Sum.inr '' {i : I | Sum.inr i ∈ extVals x}) ⊆
    extVals (x >>= f)

/-- A **full extended vals observer**: extended map satisfying all four laws —
union-upper, persistence, and the guarded intersection-lower. -/
structure FullExtendedValsObserver (m : Type u → Type u) (I : Type u) [Bind m]
    extends ExtendedValsObserver m I, ExtendedInterLowerObserver m I

end

/-! ## Reachable-support–strengthened effect observer -/

section

/-- A **reachable effect observer** combines an effect map and a vals map, with
effect laws *strengthened* to range only over `vals x` (the reachable support of `x`).

The strengthened laws are:
  eff(x >>= f) ≤ eff x ⊔ ⨆ {a // a ∈ vals x}, eff(f a)   -- reachable-join-upper
  eff x ⊓ ⨅ {a // a ∈ vals x}, eff(f a) ≤ eff(x >>= f)   -- reachable-meet-lower

**Why these are strictly stronger**: the unrestricted `⨆ a, eff(f a)` ranges
over *all* `a : α`, not just those reachable from `x`. Restricting to the
subtype `{a // a ∈ vals x}` can only decrease the supremum and increase the
infimum, so the bounds are tighter. See `Thms.lean` for the formal derivation.

**Empty support reduction**: when `vals x = ∅`:
- `⨆ (a : {a // a ∈ ∅}), eff(f a) = ⊥` (empty iSup), so the upper law becomes
  `eff(x >>= f) ≤ eff x ⊔ ⊥ = eff x`.
- `⨅ (a : {a // a ∈ ∅}), eff(f a) = ⊤` (empty iInf), so the lower law becomes
  `eff x ⊓ ⊤ = eff x ≤ eff(x >>= f)`.
Together, `eff(x >>= f) = eff x` when `vals x = ∅`. See `Thms.lean`. -/
structure ReachableEffectObserver (m : Type u → Type u) (E : Type w)
    [CompleteLattice E] [Bind m] where
  eff : ∀ {α : Type u}, m α → E
  vals : ∀ {α : Type u}, m α → Set α
  /-- Strengthened join-upper: bind effect ≤ arg effect ⊔ sup over *reachable* continuations. -/
  reachable_join_upper : ∀ {α β : Type u} (x : m α) (f : α → m β),
    eff (x >>= f) ≤ eff x ⊔ ⨆ (a : {a : α // a ∈ vals x}), eff (f a.1)
  /-- Strengthened meet-lower: arg effect ⊓ inf over *reachable* continuations ≤ bind effect. -/
  reachable_meet_lower : ∀ {α β : Type u} (x : m α) (f : α → m β),
    eff x ⊓ ⨅ (a : {a : α // a ∈ vals x}), eff (f a.1) ≤ eff (x >>= f)

/-- A reachable effect observer exposes an effect map. -/
def ReachableEffectObserver.toEffectMap {m : Type u → Type u} {E : Type w}
    [CompleteLattice E] [Bind m] (obs : ReachableEffectObserver m E) :
    EffectMap m E where
  eff := obs.eff

/-- A reachable effect observer exposes a vals map. -/
def ReachableEffectObserver.toValsMap {m : Type u → Type u} {E : Type w}
    [CompleteLattice E] [Bind m] (obs : ReachableEffectObserver m E) :
    ValsMap m where
  vals := obs.vals

end

end Silmaril.Effects

end -- expose
