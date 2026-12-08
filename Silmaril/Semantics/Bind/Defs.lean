module

public import Mathlib.Order.Atoms
public import Silmaril.Prelude.NSet.Defs

/-!
# Ordered monad classes: absorption, monotonicity, and join preservation

Three separate absorption laws for a distinguished element in a monad:
- `LeftAbsorbingUB m ub` — `ub >>= k = ub` for a named element `ub : {α} → m α`
  (models undefined behaviour: not assumed equal to `⊤` or `⊥`)
- `BotAbsorbingBind m` — `⊥ >>= k = ⊥` when `m` has a uniform bottom
- `TopAbsorbingBind m` — `⊤ >>= k = ⊤` when `m` has a uniform top

No class implies another without additional proof. In particular:
- UB is not assumed to be `⊥` or `⊤`; the relationship must be proved for each monad.
- Right absorption (`k >>= fun _ => x = x`) is never assumed here.

Monotonicity is split into two independent classes:
- `BindMonoComp m` — monotone in the computation (left argument)
- `BindMonoCont m` — pointwise monotone in the continuation (right argument)

The joint law `x ≤ y → (∀ a, f a ≤ g a) → x >>= f ≤ y >>= g` is derived from both
in `Silmaril.Semantics.Bind.Thms`.

Stronger join/meet preservation:
- `BindSupComp m` — `(x ⊔ y) >>= f = (x >>= f) ⊔ (y >>= f)` (sup in the computation)
- `BindSupCont m` — `x >>= (fun a => f a ⊔ g a) = (x >>= f) ⊔ (x >>= g)` (sup in the continuation)
- Each implies the corresponding monotonicity class (sup-preserving → monotone).
- Inf/meet preservation is recorded as NOT holding in general for `Set`; a checked
  counterexample is given in `Silmaril.Semantics.Bind.Thms`.

Atomic/coatomic pure laws on ordered fibers:
- `PureAtomicFiber m` — `pure a` is an atom (requires `OrderBot (m α)`)
- `PureMinimalFiber m` — `pure a` is minimal (no general bottom required)

`Set` singletons are atoms by inclusion (not coatoms).
`NSet` singletons are minimal but `NSet` has no general bottom;
`PureMinimalFiber NSet` is proved in `Thms` without a `Bot` instance.

## Relationship to the evaluator framework
When `Silmaril.Semantics.Evaluator.Defs` (PR #9792) lands on `main`,
`LawfulUB m ρ` will give `LeftAbsorbingUB m (CanUB.signalUB ·)` without
further assumptions — that bridge can be added without touching either file.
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
-- § 2. Split monotonicity (two independent classes)
-- ============================================================

/-- Bind is monotone in the computation (left argument): `x ≤ y → x >>= f ≤ y >>= f`. -/
class BindMonoComp (m : Type u → Type v) [Bind m]
    [∀ α : Type u, Preorder (m α)] : Prop where
  /-- Bind is monotone in the left argument. -/
  bind_mono_comp : ∀ {α β : Type u} {x y : m α} (hxy : x ≤ y) (f : α → m β),
    (x >>= f) ≤ (y >>= f)

/-- Bind is pointwise monotone in the continuation (right argument):
`(∀ a, f a ≤ g a) → x >>= f ≤ x >>= g`. -/
class BindMonoCont (m : Type u → Type v) [Bind m]
    [∀ α : Type u, Preorder (m α)] : Prop where
  /-- Bind is monotone in the right argument pointwise. -/
  bind_mono_cont : ∀ {α β : Type u} (x : m α) {f g : α → m β}
    (hfg : ∀ a, f a ≤ g a), (x >>= f) ≤ (x >>= g)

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
-- § 4. Atomic and minimal pure laws on ordered fibers
-- ============================================================

/-- `pure a` is an atom in `m α`: the only element strictly below it is `⊥`.
Requires an `OrderBot` on each fiber. Set singletons satisfy this (atoms by inclusion). -/
class PureAtomicFiber (m : Type u → Type v) [Pure m]
    [∀ α : Type u, OrderBot (m α)] : Prop where
  /-- `pure a` is an atom: nothing lies strictly between `⊥` and `pure a`. -/
  pure_isAtom : ∀ {α : Type u} (a : α), IsAtom (pure a : m α)

/-- `pure a` is minimal in `m α`: nothing is strictly below it.
No general bottom is required; this holds for `NSet` where there is no `⊥`.
`PureAtomicFiber` implies `PureMinimalFiber` when a `Bot` exists;
`PureMinimalFiber` holds for `NSet` without any such assumption. -/
class PureMinimalFiber (m : Type u → Type v) [Pure m]
    [∀ α : Type u, Preorder (m α)] : Prop where
  /-- Nothing is strictly below `pure a`. -/
  pure_minimal : ∀ {α : Type u} (a : α) (x : m α), ¬ (x < pure a)

end Silmaril.Semantics.Bind
