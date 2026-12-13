module

public import Silmaril.Semantics.Bind.Defs
public import Silmaril.Prelude.ChoiceMonad.Concrete.Thms
public import Silmaril.Prelude.NSet.Thms
public import Silmaril.Prelude.UB.Defs
public import Silmaril.Semantics.Relational.UB.Bind.Thms
import Silmaril.Proofs.Semantics.Bind.Defs

/-!
# Theorems for ordered monad classes

## Contents

1. **Derived joint monotonicity** (`bindMono`): `BindMonoComp + BindMonoCont` together give
   `x ≤ y → (∀ a, f a ≤ g a) → x >>= f ≤ y >>= g`.

2. **Sup preservation implies monotonicity**:
   - `bindMonoComp_of_bindSupComp` : `BindSupComp m → BindMonoComp m`
   - `bindMonoCont_of_bindSupCont` : `BindSupCont m → BindMonoCont m`

3. **`NSet` instances**: `BindMonoComp`, `BindMonoCont`, `BindSupComp`, `BindSupCont`,
   `PureMinimalFiber NSet`. Longer proofs are in `Silmaril.Proofs.Semantics.Bind.Defs`.

4. **`UB` monad** (`Monad UB`): `UB.ub` is a left zero for bind (`LeftAbsorbingUB UB`).
   The monad instance is defined here; `UB.ub` is not assumed to be `⊤` or `⊥`.

5. **Catastrophic bind** has both absorption laws and both monotonicity laws.
   These proofs use the named bind without installing a global instance.

6. **Sets** with Mathlib's `Set.monad` have atomic singletons and absorb the
   empty input. Binary meets need not commute with bind.
-/

@[expose] public section

namespace Silmaril.Semantics.Bind

open Silmaril

universe u v

-- ============================================================
-- § 1. Joint monotonicity derived from split classes
-- ============================================================

/-- Joint monotonicity: `BindMonoComp` and `BindMonoCont` together give the standard
`x ≤ y → (∀ a, f a ≤ g a) → x >>= f ≤ y >>= g`. -/
theorem bindMono {m : Type u → Type v} [Bind m] [∀ α, Preorder (m α)]
    [BindMonoComp m] [BindMonoCont m]
    {α β : Type u} {x y : m α} {f g : α → m β}
    (hxy : x ≤ y) (hfg : ∀ a, f a ≤ g a) : (x >>= f) ≤ (y >>= g) :=
  le_trans (BindMonoComp.bind_mono_comp hxy f) (BindMonoCont.bind_mono_cont y hfg)

-- ============================================================
-- § 2. Sup preservation implies monotonicity; bundled BindMono
-- ============================================================

/-- `BindSupComp` implies `BindMonoComp`: distributing over sup in the left argument
implies monotonicity in the left argument. -/
theorem bindMonoComp_of_bindSupComp {m : Type u → Type v} [Bind m]
    [∀ α : Type u, SemilatticeSup (m α)] [BindSupComp m] : BindMonoComp m where
  bind_mono_comp {α β} {x y} hxy f :=
    calc x >>= f ≤ (x >>= f) ⊔ (y >>= f) := le_sup_left
      _ = (x ⊔ y) >>= f := (BindSupComp.bind_sup_comp x y f).symm
      _ = y >>= f := by rw [sup_eq_right.mpr hxy]

/-- `BindSupCont` implies `BindMonoCont`: distributing over pointwise sup in the right
argument implies pointwise monotonicity in the right argument. -/
theorem bindMonoCont_of_bindSupCont {m : Type u → Type v} [Bind m]
    [∀ α : Type u, SemilatticeSup (m α)] [BindSupCont m] : BindMonoCont m where
  bind_mono_cont {α β} x {f g} hfg :=
    calc x >>= f ≤ (x >>= f) ⊔ (x >>= g) := le_sup_left
      _ = x >>= fun a => f a ⊔ g a := (BindSupCont.bind_sup_cont x f g).symm
      _ = x >>= g := by rw [show (fun a => f a ⊔ g a) = g from funext fun a =>
            sup_eq_right.mpr (hfg a)]

/-- `BindSupComp` implies `BindMonoComp` as an instance. -/
instance (priority := 100) instBindMonoCompOfSupComp {m : Type u → Type v} [Bind m]
    [∀ α : Type u, SemilatticeSup (m α)] [BindSupComp m] : BindMonoComp m :=
  bindMonoComp_of_bindSupComp

/-- `BindSupCont` implies `BindMonoCont` as an instance. -/
instance (priority := 100) instBindMonoContOfSupCont {m : Type u → Type v} [Bind m]
    [∀ α : Type u, SemilatticeSup (m α)] [BindSupCont m] : BindMonoCont m :=
  bindMonoCont_of_bindSupCont

/-- Derive `BindMono` from the two halves at lower priority.
Chain: `[BindSupComp][BindSupCont]` → `[BindMonoComp][BindMonoCont]` → `[BindMono]`. -/
instance (priority := 100) instBindMonoOfHalves {m : Type u → Type v} [Bind m]
    [∀ α : Type u, Preorder (m α)] [BindMonoComp m] [BindMonoCont m] : BindMono m where
  bind_mono_comp := BindMonoComp.bind_mono_comp
  bind_mono_cont := BindMonoCont.bind_mono_cont

-- ============================================================
-- § 3. NSet instances
-- ============================================================

section NSetInstances

variable {α β : Type u}

/-- `NSet.bind` is monotone in the left argument (`BindMonoComp`). -/
instance : BindMonoComp NSet where
  bind_mono_comp hxy _f :=
    NSet.bind_mono hxy (fun _ => le_refl _)

/-- `NSet.bind` is pointwise monotone in the right argument (`BindMonoCont`). -/
instance : BindMonoCont NSet where
  bind_mono_cont := fun {_ _} x {_ _} hfg => NSet.bind_mono (le_refl x) hfg

/-- `NSet.bind` distributes over binary sup in the left argument (`BindSupComp`). -/
instance : BindSupComp NSet where
  bind_sup_comp s t f :=
    Proofs.Semantics.Bind.nset_bind_sup_comp s t f

/-- `NSet.bind` distributes over pointwise sup in the right argument (`BindSupCont`). -/
instance : BindSupCont NSet where
  bind_sup_cont s f g :=
    Proofs.Semantics.Bind.nset_bind_sup_cont s f g

/-- `NSet.singleton a` is minimal in `NSet α`: nothing is strictly below it.
`NSet` has no general `⊥`, so this is stated without an `OrderBot` requirement. -/
instance : PureMinimalFiber NSet where
  pure_minimal a x :=
    Proofs.Semantics.Bind.nset_pure_minimal a x

/-- Named restatement: `NSet.singleton a` is minimal. -/
theorem nset_singleton_minimal (a : α) (x : NSet α) : ¬ (x < NSet.singleton a) :=
  PureMinimalFiber.pure_minimal a x

/-- `NSet` does NOT satisfy `PureMaximalFiber` on carriers with ≥ 2 elements:
`NSet.singleton (ULift.up false) ⊔ NSet.singleton (ULift.up true)` is strictly above
`NSet.singleton (ULift.up false)`.

We use `ULift Bool` as the witness type so that it lives at the module's universe `u`,
avoiding the `Bool : Type 0 ≠ Type u` mismatch that arises with a bare `Bool`. -/
theorem nset_pure_not_maximal : ¬ PureMaximalFiber NSet :=
  Proofs.Semantics.Bind.nset_pure_not_maximal

/-!
`NSet` does NOT satisfy `PureCoatomicFiber`: on `ℕ` the chain
`{0} < {0, 1} < NSet.univ` witnesses that `{0}` is not a coatom.

The class `PureCoatomicFiber NSet` cannot be formed globally because
`OrderTop (NSet α)` requires `Nonempty α`; there is no uniform
`∀ α, OrderTop (NSet α)` instance. No instance for `PureCoatomicFiber NSet`
should be registered. -/

/-- NSet has no general binary inf: `NSet.no_inf` shows no `SemilatticeInf NSet` exists
on a carrier with two distinct elements, hence `BindInfComp` and `BindInfCont` have no
general `NSet` instances. -/
theorem nset_no_bindInfComp_in_general [Nontrivial α] :
    ¬ ∃ inf : NSet α → NSet α → NSet α, ∀ x y, inf x y ≤ x ∧ inf x y ≤ y :=
  NSet.no_inf

end NSetInstances

-- ============================================================
-- § 4. UB monad and left absorption
-- ============================================================

/-- `UB α` is a monad: `pure` returns `.ok a` and `bind` propagates `.ub` as a left zero.
This does not add an order to `UB α`; absorption is independent of any order. -/
instance : Monad UB where
  map := UB.map
  pure a := .ok a
  bind
    | .ok a, k => k a
    | .ub, _ => .ub

/-- `UB.ub` is a left zero for the `UB` bind: undefined behaviour absorbs any
continuation. This is `LeftAbsorbingUB UB (fun {_} => .ub)`. -/
instance : LeftAbsorbingUB UB (fun {_} => .ub) where
  ub_bind _k := rfl

/-- `UB.ub >>= k = UB.ub` for any continuation `k`. -/
@[simp]
theorem ub_ub_bind {α β : Type u} (k : α → UB β) : (UB.ub >>= k : UB β) = UB.ub := rfl

/-- `UB.ok a >>= k = k a`: ordinary results pass through. -/
@[simp]
theorem ub_ok_bind {α β : Type u} (a : α) (k : α → UB β) :
    (UB.ok a >>= k) = k a := rfl

/-- `UB.ub` is not `UB.ok a`: the UB element is distinct from any ordinary result.
The UB absorption is independent of any order on `UB`. -/
theorem ub_ub_ne_ok {α : Type u} (a : α) : (UB.ub : UB α) ≠ UB.ok a := nofun

-- ============================================================
-- § 5. Catastrophic bridge lemmas
-- ============================================================

/-!
## Bridge: `Catastrophic.bind` satisfies top- and bot-absorption

`Catastrophic α = WithTop (Set α)` does not carry a global `Monad` instance
(to avoid conflicting with `WithTop`'s other instances), so `TopAbsorbingBind` and
`BotAbsorbingBind` are not registered as typeclass instances here.

The laws are proved in `Silmaril.Semantics.Relational.UB.Bind.Thms`:
- `Catastrophic.bind_top k : Catastrophic.bind ⊤ k = ⊤`
- `Catastrophic.bind_bot k : Catastrophic.bind ⊥ k = ⊥`

The class witnesses below use this bind locally. -/

section Catastrophic

open Relational.UB

/-- All four laws hold for the same bind, without changing instance search on `WithTop`. -/
theorem catastrophic_bind_laws :
    letI : Bind Catastrophic := ⟨@Catastrophic.bind⟩
    TopAbsorbingBind Catastrophic ∧ BotAbsorbingBind Catastrophic ∧
      BindMonoComp Catastrophic ∧ BindMonoCont Catastrophic :=
  letI : Bind Catastrophic := ⟨@Catastrophic.bind⟩
  ⟨⟨Catastrophic.bind_top⟩, ⟨Catastrophic.bind_bot⟩,
    ⟨fun h _ => Catastrophic.bind_mono h (fun _ => le_rfl)⟩,
    ⟨fun {_ _} _ {_ _} h => Catastrophic.bind_mono le_rfl h⟩⟩

end Catastrophic

/-- Top-absorption for `Catastrophic.bind`. Restatement of `bind_top`. -/
theorem catastrophic_top_absorbing {α β : Type u}
    (k : α → Relational.UB.Catastrophic β) :
    Relational.UB.Catastrophic.bind ⊤ k = ⊤ :=
  Relational.UB.Catastrophic.bind_top k

/-- Bot-absorption for `Catastrophic.bind`. Restatement of `bind_bot`. -/
theorem catastrophic_bot_absorbing {α β : Type u}
    (k : α → Relational.UB.Catastrophic β) :
    Relational.UB.Catastrophic.bind ⊥ k = ⊥ :=
  Relational.UB.Catastrophic.bind_bot k

/-- The UB top of `Catastrophic` is distinct from its bottom: the top-absorbing UB element
is not the same as the bot-absorbing empty element. Neither assumption is needed; they
are distinct by the structure of `WithTop`. -/
theorem catastrophic_top_ne_bot {α : Type u} :
    (⊤ : Relational.UB.Catastrophic α) ≠ ⊥ :=
  top_ne_bot

-- ============================================================
-- § 6. Mathlib's set monad
-- ============================================================

theorem set_singleton_isAtom {α : Type u} (a : α) : IsAtom ({a} : Set α) :=
  Set.isAtom_singleton a

section Sets

attribute [local instance] Set.monad

instance : BotAbsorbingBind Set where
  bot_bind k := by simp [Set.bind_def]

instance : PureAtomicFiber Set where
  pure_isAtom := Set.isAtom_singleton

/-- Two disjoint inputs can produce the same result. -/
theorem set_bindInfComp_fails :
    ∃ (s t : Set Bool) (f : Bool → Set Bool),
      ((s ⊓ t) >>= f) ≠ ((s >>= f) ⊓ (t >>= f)) := by
  refine ⟨{false}, {true}, fun _ => Set.univ, ?_⟩
  intro h
  simpa [Set.bind_def] using congrArg (fun s : Set Bool => false ∈ s) h

end Sets

end Silmaril.Semantics.Bind
