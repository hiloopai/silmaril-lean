module

public import Mathlib.Order.Atoms
public import Silmaril.Prelude.NSet.Defs

/-!
# Ordered monad classes: absorption, monotonicity, and join preservation

## Absorption laws (three separate classes)
- `LeftAbsorbingUB m ub` — `ub >>= k = ub` for a named element `ub : {α} → m α`
  (models undefined behaviour: not assumed equal to `⊤` or `⊥`)
- `BotAbsorbingBind m` — `⊥ >>= k = ⊥` when `m` has a uniform bottom
- `TopAbsorbingBind m` — `⊤ >>= k = ⊤` when `m` has a uniform top

No class implies another without additional proof. In particular:
- UB is not assumed to be `⊥` or `⊤`; the relationship must be proved for each monad.
- Right absorption (`k >>= fun _ => x = x`) is never assumed here.
- All three classes require only `[Bind m]`, not `[Monad m]`.

## Monotonicity (split and bundled)
- `BindMonoComp m` — monotone in the computation (left argument); needs only `[Bind m]`
- `BindMonoCont m` — pointwise monotone in the continuation; needs only `[Bind m]`
- `BindMono m` — bundles both; `extends BindMonoComp, BindMonoCont`. Derivation instance
  `instBindMonoOfHalves` goes the other way at lower priority; no loop.

## Stronger join preservation (each implies its half of `BindMono`)
- `BindSupComp m` — `(x ⊔ y) >>= f = (x >>= f) ⊔ (y >>= f)` (sup in the computation)
- `BindSupCont m` — `x >>= (fun a => f a ⊔ g a) = (x >>= f) ⊔ (x >>= g)` (pointwise)
- Instances `instBindMonoCompOfSupComp` / `instBindMonoContOfSupCont` make the
  implication explicit and trigger `instBindMonoOfHalves` automatically.
- Inf/meet preservation is NOT guaranteed; a checked counterexample is in `Thms`.

## Atomic, minimal, coatomic, and maximal pure laws
- `PureAtomicFiber m`   — `pure a` is an atom; needs `[OrderBot (m α)]`
- `PureMinimalFiber m`  — `pure a` is minimal; no `Bot` required
- `PureCoatomicFiber m` — `pure a` is a coatom; needs `[OrderTop (m α)]`; order-dual of atomic
- `PureMaximalFiber m`  — `pure a` is maximal; no `Top` required; order-dual of minimal

**Instances and counterexamples** in `Thms`:
- `Set` singletons are atoms by inclusion (`set_singleton_isAtom`, pure lattice fact;
  no `Bind Set` / `Monad Set` instance is available in this Lean fork)
- `NSet` singletons are minimal (not maximal: `NSet.univ` ≥ singleton when α is Nonempty)
- `PureCoatomicFiber` and `PureMaximalFiber` have no instances for Set or NSet

## Relationship to the existing UB framework on main
On main, the matching left-absorbing UB interface is `UB.ub : UB α` (single-step tag,
`Silmaril.Prelude.UB.Defs`). With the `Monad UB` instance added in `Thms`, the instance
`instance : LeftAbsorbingUB UB (fun => .ub)` is **executable** (not just a comment).

`Catastrophic.bind_top` establishes top-absorption for `Catastrophic.bind`, but since
`Catastrophic ·` carries no `Bind` instance (to avoid `WithTop` conflicts), only a
bridge lemma is provided; a `TopAbsorbingBind` class instance would need a `Bind` instance.

When `Silmaril.Semantics.Evaluator.Defs` (PR #9792) lands, `LawfulUB m ρ` will give
`LeftAbsorbingUB m (CanUB.signalUB ·)` with a one-line proof; that bridge can be added
without touching either file.

## Module names for downstream tasks
Tasks 98eb2670 (transformer preservation) and 2d892a63 (monadic-input WP) may use:
- `Silmaril.Semantics.Bind.Defs` — class definitions
- `Silmaril.Semantics.Bind.Thms` — instances for NSet, UB, Set; Catastrophic bridge lemmas
- Key classes: `LeftAbsorbingUB`, `BotAbsorbingBind`, `TopAbsorbingBind`,
  `BindMonoComp`, `BindMonoCont`, `BindMono`, `BindSupComp`, `BindSupCont`,
  `PureAtomicFiber`, `PureMinimalFiber`, `PureCoatomicFiber`, `PureMaximalFiber`
- Do NOT import `Thms` from definition modules; import `Defs` only where classes are needed.
-/

@[expose] public section

namespace Silmaril.Semantics.Bind

universe u v

-- ============================================================
-- § 1. Absorption laws (three separate classes)
-- ============================================================

/-- A monad with a distinguished left-zero "UB" element: `ub >>= k = ub`.
This models undefined behaviour that absorbs any continuation.
Not assumed to equal `⊤` or `⊥`; the relationship must be proved for each monad. -/
class LeftAbsorbingUB (m : Type u → Type v) [Bind m]
    (ub : {α : Type u} → m α) : Prop where
  /-- The UB element absorbs any bind continuation. -/
  ub_bind : ∀ {α β : Type u} (k : α → m β), (ub : m α) >>= k = (ub : m β)

/-- The bottom element of an ordered monad is a left zero for bind.
Requires a uniform `Bot (m α)` for all `α`. -/
class BotAbsorbingBind (m : Type u → Type v) [Bind m]
    [∀ α : Type u, Bot (m α)] : Prop where
  /-- Bottom absorbs any continuation. -/
  bot_bind : ∀ {α β : Type u} (k : α → m β), (⊥ : m α) >>= k = ⊥

/-- The top element of an ordered monad is a left zero for bind.
Requires a uniform `Top (m α)` for all `α`. -/
class TopAbsorbingBind (m : Type u → Type v) [Bind m]
    [∀ α : Type u, Top (m α)] : Prop where
  /-- Top absorbs any continuation. -/
  top_bind : ∀ {α β : Type u} (k : α → m β), (⊤ : m α) >>= k = ⊤

-- ============================================================
-- § 2. Split monotonicity and bundled class
-- ============================================================

/-- Bind is monotone in the computation (left argument): `x ≤ y → x >>= f ≤ y >>= f`.
Requires only `[Bind m]`; does not require `[Monad m]` or `[Pure m]`. -/
class BindMonoComp (m : Type u → Type v) [Bind m]
    [∀ α : Type u, Preorder (m α)] : Prop where
  /-- Bind is monotone in the left argument. -/
  bind_mono_comp : ∀ {α β : Type u} {x y : m α} (_ : x ≤ y) (f : α → m β),
    (x >>= f) ≤ (y >>= f)

/-- Bind is pointwise monotone in the continuation (right argument):
`(∀ a, f a ≤ g a) → x >>= f ≤ x >>= g`.
Requires only `[Bind m]`; does not require `[Monad m]` or `[Pure m]`. -/
class BindMonoCont (m : Type u → Type v) [Bind m]
    [∀ α : Type u, Preorder (m α)] : Prop where
  /-- Bind is monotone in the right argument pointwise. -/
  bind_mono_cont : ∀ {α β : Type u} (x : m α) {f g : α → m β}
    (_ : ∀ a, f a ≤ g a), (x >>= f) ≤ (x >>= g)

/-- Bind is jointly monotone: bundles `BindMonoComp` and `BindMonoCont`.
The joint law `bindMono` is in `Thms`.

**No loop**: `extends` automatically gives `[BindMono m] → [BindMonoComp m]` and
`[BindMono m] → [BindMonoCont m]` via projections. The derivation instance
`instBindMonoOfHalves` goes the **other** direction at lower priority (100 < 1000),
so Lean will not loop: reaching `BindMono` from two halves does not re-enter via
the projections. -/
class BindMono (m : Type u → Type v) [Bind m]
    [∀ α : Type u, Preorder (m α)] : Prop
    extends BindMonoComp m, BindMonoCont m

-- ============================================================
-- § 3. Sup preservation (strictly stronger than monotonicity)
-- ============================================================

/-- Bind preserves binary sup in the computation:
`(x ⊔ y) >>= f = (x >>= f) ⊔ (y >>= f)`.
Stronger than `BindMonoComp`; the derivation is in `Thms`. -/
class BindSupComp (m : Type u → Type v) [Bind m]
    [∀ α : Type u, SemilatticeSup (m α)] : Prop where
  /-- Bind distributes over sup in the left argument. -/
  bind_sup_comp : ∀ {α β : Type u} (x y : m α) (f : α → m β),
    (x ⊔ y) >>= f = (x >>= f) ⊔ (y >>= f)

/-- Bind preserves binary sup in the continuation pointwise:
`x >>= (fun a => f a ⊔ g a) = (x >>= f) ⊔ (x >>= g)`.
Stronger than `BindMonoCont`; the derivation is in `Thms`. -/
class BindSupCont (m : Type u → Type v) [Bind m]
    [∀ α : Type u, SemilatticeSup (m α)] : Prop where
  /-- Bind distributes over pointwise sup in the right argument. -/
  bind_sup_cont : ∀ {α β : Type u} (x : m α) (f g : α → m β),
    (x >>= fun a => f a ⊔ g a) = (x >>= f) ⊔ (x >>= g)

-- ============================================================
-- § 4. Atomic, minimal, coatomic, and maximal pure laws
-- ============================================================

/-- `pure a` is an atom in `m α`: the only element strictly below it is `⊥`.
Requires an `OrderBot` on each fiber. `Set` singletons satisfy this (atoms by inclusion).

**Not coatomic for `Set`**: there are sets strictly between `{a}` and `Set.univ`, so
do not register `PureCoatomicFiber Set`. -/
class PureAtomicFiber (m : Type u → Type v) [Pure m]
    [∀ α : Type u, PartialOrder (m α)] [∀ α : Type u, OrderBot (m α)] : Prop where
  /-- `pure a` is an atom: nothing lies strictly between `⊥` and `pure a`. -/
  pure_isAtom : ∀ {α : Type u} (a : α), IsAtom (pure a : m α)

/-- `pure a` is minimal in `m α`: nothing is strictly below it.
No general bottom is required; this holds for `NSet` where there is no `⊥`.
`PureAtomicFiber` implies `PureMinimalFiber` when a `Bot` exists;
`PureMinimalFiber NSet` holds without any `Bot` assumption. -/
class PureMinimalFiber (m : Type u → Type v) [Pure m]
    [∀ α : Type u, Preorder (m α)] : Prop where
  /-- Nothing is strictly below `pure a`. -/
  pure_minimal : ∀ {α : Type u} (a : α) (x : m α), ¬ (x < pure a)

/-- `pure a` is a coatom in `m α`: the only element strictly above it is `⊤`.
Order-dual of `PureAtomicFiber`; requires an `OrderTop` on each fiber.

**Counterexample**: `Set ·` does NOT satisfy this — for `a : α`, there exist sets
strictly between `{a}` and `Set.univ` (any set containing `a` and at least one other
element). Similarly, `NSet` singletons are minimal, not coatomic.
Provide instances only where verified. -/
class PureCoatomicFiber (m : Type u → Type v) [Pure m]
    [∀ α : Type u, PartialOrder (m α)] [∀ α : Type u, OrderTop (m α)] : Prop where
  /-- `pure a` is a coatom: nothing lies strictly between `pure a` and `⊤`. -/
  pure_isCoatom : ∀ {α : Type u} (a : α), IsCoatom (pure a : m α)

/-- `pure a` is maximal in `m α`: nothing is strictly above it.
Order-dual of `PureMinimalFiber`; no `Top` required.

**Counterexample**: `NSet ·` does NOT satisfy this — when `α` is nonempty,
`NSet.univ` is strictly above `NSet.singleton a` (it contains all elements,
while the singleton contains only `a`). -/
class PureMaximalFiber (m : Type u → Type v) [Pure m]
    [∀ α : Type u, Preorder (m α)] : Prop where
  /-- Nothing is strictly above `pure a`. -/
  pure_maximal : ∀ {α : Type u} (a : α) (x : m α), ¬ (pure a < x)

end Silmaril.Semantics.Bind
