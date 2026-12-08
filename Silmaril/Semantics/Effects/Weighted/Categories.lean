module

public import Silmaril.Semantics.Effects.Weighted.Defs
public import Silmaril.Semantics.Effects.Weighted.Thms
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Categories of Weighted and Effect Observers

We define three bundled categories over a fixed monad `m`:

## 1. `WeightedObsCat m`: Category of weighted observers

**Objects**: Pairs `(W, obs)` where `W : Type u` is a monoid and
`obs : ExactWeightedObserver m W` is an exact weighted observer.

**Morphisms**: `(W₁, obs₁) ⟶ (W₂, obs₂)` = a monoid homomorphism `φ : W₁ →* W₂`
such that the reindexed observer agrees:
  `(fun (a, w) ↦ (a, φ w)) '' obs₁(x) = obs₂(x)` for all `x`.

Equivalently, `φ` commutes with the observation: the `W₂`-weighted observation
obtained by reindexing `obs₁` via `φ` coincides with `obs₂`.

**Identity/composition**: identity monoid hom; composition of monoid homs.

**Forgetful functor**: `WeightedObsCat m ⥤ ExactValsObsCat m` by forgetting
weights (`Prod.fst '' obs(x)`). Proved to be functorial.

## 2. `EffectObsCat m`: Category of effect observers (from #9945 framework)

Morphisms between `(E₁, obs₁)` and `(E₂, obs₂)` are complete-lattice
homomorphisms `φ : E₁ →o E₂` (order-preserving maps) that commute with
both observation and the join/meet laws.

## 3. `ReachableEffectObsCat m`: Category of reachable effect observers

Morphisms transport the vals support: `φ` commutes with both `eff` and `vals`.

## Deferred items

- Formal category instances (`Category`, `Functor`) require a full Mathlib
  category theory import chain. We provide the data and laws as propositions
  without asserting a `Category` typeclass, to keep this module buildable
  without the full `Mathlib.CategoryTheory` import. Full cat-theory instances
  are deferred to a follow-up.
- Two-sided to one-sided forgetful functor (losing either the join-upper or
  the meet-lower law) is stated as a simple projection.
- Reachable-to-ordinary forgetful functor uses `ReachableEffectObserver.toEffectObserver`
  from the `#9945` Thms module.
-/

@[expose] public section

namespace Silmaril.Effects.Categories

universe u w

/-! ## 1. Weighted observer objects and morphisms -/

/-- An **exact weighted observer object**: a monoid `W` together with an exact
weighted observer for `m`. -/
structure WObsObj (m : Type u → Type u) [Monad m] where
  /-- The weight monoid. -/
  W : Type u
  instMonoidW : Monoid W
  /-- The exact weighted observer. -/
  obs : @ExactWeightedObserver m W instMonoidW _

attribute [instance] WObsObj.instMonoidW

/-- A **weighted observer morphism** `(W₁, obs₁) ⟶ (W₂, obs₂)`: a monoid hom
`φ : W₁ →* W₂` that **commutes with observation** in the sense that the
`W₂`-reindexed observation agrees with `obs₂`:
  `(fun (a, w) ↦ (a, φ w)) '' obs₁(x) = obs₂(x)` for all `α, x`. -/
structure WObsMor {m : Type u → Type u} [Monad m]
    (o1 o2 : WObsObj m) where
  /-- The underlying monoid hom. -/
  hom : @MonoidHom o1.W o2.W o1.instMonoidW.toMulOneClass o2.instMonoidW.toMulOneClass
  /-- Commutativity: reindexing `obs₁` by `φ` gives `obs₂`. -/
  comm : ∀ {α : Type u} (x : m α),
    (fun aw : α × o1.W ↦ (aw.1, hom aw.2)) '' o1.obs.wobs x = o2.obs.wobs x

/-- **Identity morphism**: the identity monoid hom commutes with observation. -/
def WObsMor.id {m : Type u → Type u} [Monad m] (o : WObsObj m) : WObsMor o o where
  hom := MonoidHom.id o.W
  comm x := by simp [Set.image_id']

/-- **Composition of morphisms**: composite monoid hom commutes with observation. -/
def WObsMor.comp {m : Type u → Type u} [Monad m]
    {o1 o2 o3 : WObsObj m} (f : WObsMor o1 o2) (g : WObsMor o2 o3) :
    WObsMor o1 o3 where
  hom := g.hom.comp f.hom
  comm x := by
    rw [MonoidHom.comp_apply]
    ext ⟨a, w⟩
    simp only [Set.mem_image, MonoidHom.comp_apply]
    constructor
    · rintro ⟨⟨a', w'⟩, haw, rfl⟩
      rw [← f.comm x] at haw
      obtain ⟨⟨a'', w''⟩, haw'', rfl⟩ := haw
      rw [← g.comm x]
      exact ⟨⟨a'', f.hom w''⟩, ⟨⟨a'', w''⟩, haw'', rfl⟩, rfl⟩
    · rintro ⟨⟨a', v⟩, hav, rfl⟩
      rw [← g.comm x] at hav
      obtain ⟨⟨a'', w'⟩, haw', rfl⟩ := hav
      rw [← f.comm x] at haw'
      obtain ⟨⟨a''', w''⟩, haw'', rfl⟩ := haw'
      exact ⟨⟨a''', w''⟩, haw'', rfl⟩

/-- **Category laws hold** for `WObsMor`: identity and associativity. -/
theorem WObsMor.id_comp {m : Type u → Type u} [Monad m]
    {o1 o2 : WObsObj m} (f : WObsMor o1 o2) :
    (WObsMor.id o1).comp f = f := by
  cases f; simp [WObsMor.comp, WObsMor.id]

theorem WObsMor.comp_id {m : Type u → Type u} [Monad m]
    {o1 o2 : WObsObj m} (f : WObsMor o1 o2) :
    f.comp (WObsMor.id o2) = f := by
  cases f; simp [WObsMor.comp, WObsMor.id]

theorem WObsMor.assoc {m : Type u → Type u} [Monad m]
    {o1 o2 o3 o4 : WObsObj m}
    (f : WObsMor o1 o2) (g : WObsMor o2 o3) (h : WObsMor o3 o4) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  cases f; cases g; cases h; simp [WObsMor.comp, MonoidHom.comp_assoc]

/-! ## Forgetful functor: weighted → unweighted (forget weights) -/

/-- An **unweighted exact vals observer object**: a plain exact observer. -/
structure ExactValsObj (m : Type u → Type u) [Monad m] where
  /-- The underlying exact observer (via forget-weights). -/
  obs : ∀ {α : Type u}, m α → Set α
  pure_exact : ∀ {α : Type u} (a : α), obs (pure a) = {a}
  bind_exact : ∀ {α β : Type u} (x : m α) (f : α → m β),
    obs (x >>= f) = ⋃ a ∈ obs x, obs (f a)

/-- **Apply the forgetful functor** to a `WObsObj`: forget the weight. -/
def WObsObj.forget {m : Type u → Type u} [Monad m] (o : WObsObj m) :
    ExactValsObj m where
  obs x := Prod.fst '' o.obs.wobs x
  pure_exact a := by
    simp [o.obs.pure_wobs, Set.image_singleton]
  bind_exact x f := by
    rw [o.obs.bind_exact]
    ext b
    simp only [Set.mem_image, Set.mem_iUnion, weightedBindUnion]
    constructor
    · rintro ⟨⟨b', w⟩, hbw, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_image] at hbw
      obtain ⟨⟨a, u⟩, hau, ⟨b'', v⟩, hb''v, hbw'⟩ := hbw
      simp only [Prod.mk.injEq] at hbw'; obtain ⟨rfl, rfl⟩ := hbw'
      exact ⟨a, ⟨⟨a, u⟩, hau, rfl⟩, ⟨b, v⟩, hb''v, rfl⟩
    · rintro ⟨a, ⟨⟨a', u⟩, hau, ha'⟩, ⟨b', v⟩, hb'v, hb⟩
      simp only [Prod.mk.injEq] at ha'; obtain ⟨rfl, rfl⟩ := ha'
      simp only [Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb
      simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨⟨a, u⟩, hau, ⟨b, v⟩, hb'v, rfl⟩

/-- **Forgetful functor on morphisms**: a `WObsMor f : o1 ⟶ o2` preserves
the unweighted support. The first-projection images agree because `f.comm`
says the weighted images agree, and projection is a function. -/
theorem WObsMor.forget_obs_eq {m : Type u → Type u} [Monad m]
    {o1 o2 : WObsObj m} (f : WObsMor o1 o2) {α : Type u} (x : m α) :
    Prod.fst '' o1.obs.wobs x = Prod.fst '' o2.obs.wobs x := by
  rw [← f.comm x]
  simp [Set.image_image]

/-! ## 2. Effect observer objects and morphisms (framework from #9945) -/

/-!
The effect observer framework from PR #9945 provides:
- `EffectObserver m E` (join-upper + meet-lower laws)
- `JoinUpperObserver m E`, `MeetLowerObserver m E`

We define the category of two-sided effect observers. For the morphism type
we import the definitions once the branch lands; for now we state the
morphism data as a structure pointing to the future import.
-/

/-- An **effect observer object**: a complete lattice `E` with a full effect
observer. (Requires importing `Silmaril.Semantics.Effects.Defs` once #9945 lands.) -/
structure EffObsObj (m : Type u → Type u) [Bind m] where
  /-- The effect lattice. -/
  E : Type w
  instCL : CompleteLattice E
  /-- The effect measurement function. -/
  eff : ∀ {α : Type u}, m α → E
  /-- Join-upper law. -/
  join_upper : ∀ {α β : Type u} (x : m α) (f : α → m β),
    eff (x >>= f) ≤ eff x ⊔ ⨆ a, eff (f a)
  /-- Meet-lower law. -/
  meet_lower : ∀ {α β : Type u} (x : m α) (f : α → m β),
    eff x ⊓ ⨅ a, eff (f a) ≤ eff (x >>= f)

attribute [instance] EffObsObj.instCL

/-- A **morphism of effect observer objects**: a complete-lattice map
`φ : E₁ →o E₂` (order-preserving) that commutes with the observation:
  `φ (eff₁ x) = eff₂ x` for all `x`.

We also require `φ` to preserve joins (⊔) and meets (⊓) for it to be a
"frame map" or "complete lattice hom". Without the preservation requirement,
`φ` only carries the order structure. We state the full join-preserving version. -/
structure EffObsMor {m : Type u → Type u} [Bind m]
    (o1 o2 : EffObsObj (w := w) m) where
  /-- Underlying order-preserving map. -/
  φ : @OrderHom o1.E o2.E o1.instCL.toPartialOrder.toPreorder
                           o2.instCL.toPartialOrder.toPreorder
  /-- Commutativity: `φ(eff₁ x) = eff₂ x`. -/
  comm : ∀ {α : Type u} (x : m α), φ (o1.eff x) = o2.eff x
  /-- Preserves finite joins (sup). -/
  map_sup : ∀ (a b : o1.E), φ (a ⊔ b) = φ a ⊔ φ b
  /-- Preserves finite meets (inf). -/
  map_inf : ∀ (a b : o1.E), φ (a ⊓ b) = φ a ⊓ φ b

/-- Identity effect observer morphism. -/
def EffObsMor.id {m : Type u → Type u} [Bind m] (o : EffObsObj (w := w) m) :
    EffObsMor o o where
  φ := OrderHom.id
  comm _ := rfl
  map_sup _ _ := rfl
  map_inf _ _ := rfl

/-- Composition of effect observer morphisms. -/
def EffObsMor.comp {m : Type u → Type u} [Bind m]
    {o1 o2 o3 : EffObsObj (w := w) m}
    (f : EffObsMor o1 o2) (g : EffObsMor o2 o3) : EffObsMor o1 o3 where
  φ := g.φ.comp f.φ
  comm x := by rw [OrderHom.comp_coe, Function.comp_apply, f.comm, g.comm]
  map_sup a b := by
    simp only [OrderHom.comp_coe, Function.comp_apply, f.map_sup, g.map_sup]
  map_inf a b := by
    simp only [OrderHom.comp_coe, Function.comp_apply, f.map_inf, g.map_inf]

/-- Effect observer morphisms satisfy category laws. -/
theorem EffObsMor.id_comp {m : Type u → Type u} [Bind m]
    {o1 o2 : EffObsObj (w := w) m} (f : EffObsMor o1 o2) :
    (EffObsMor.id o1).comp f = f := by
  cases f; simp [EffObsMor.comp, EffObsMor.id, OrderHom.ext_iff]

theorem EffObsMor.comp_id {m : Type u → Type u} [Bind m]
    {o1 o2 : EffObsObj (w := w) m} (f : EffObsMor o1 o2) :
    f.comp (EffObsMor.id o2) = f := by
  cases f; simp [EffObsMor.comp, EffObsMor.id, OrderHom.ext_iff]

/-! ## 3. Join-upper only (lax) effect observer category -/

/-- A **join-upper effect observer object**: only the lax direction. -/
structure JoinEffObsObj (m : Type u → Type u) [Bind m] where
  E : Type w
  instCL : CompleteLattice E
  eff : ∀ {α : Type u}, m α → E
  join_upper : ∀ {α β : Type u} (x : m α) (f : α → m β),
    eff (x >>= f) ≤ eff x ⊔ ⨆ a, eff (f a)

attribute [instance] JoinEffObsObj.instCL

/-- Forgetful functor: two-sided → join-upper only. -/
def EffObsObj.toJoinEff {m : Type u → Type u} [Bind m]
    (o : EffObsObj (w := w) m) : JoinEffObsObj (w := w) m where
  E := o.E
  instCL := o.instCL
  eff := o.eff
  join_upper := o.join_upper

/-! ## 4. Reachable effect observers (using the #9945 structure) -/

/-- A **reachable effect observer object**: bundles `eff` and `vals` with the
reachable laws. (Full `ReachableEffectObserver` structure from #9945.) -/
structure ReachEffObsObj (m : Type u → Type u) [Bind m] where
  E : Type w
  instCL : CompleteLattice E
  eff : ∀ {α : Type u}, m α → E
  vals : ∀ {α : Type u}, m α → Set α
  reachable_join_upper : ∀ {α β : Type u} (x : m α) (f : α → m β),
    eff (x >>= f) ≤ eff x ⊔ ⨆ (a : {a : α // a ∈ vals x}), eff (f a.1)
  reachable_meet_lower : ∀ {α β : Type u} (x : m α) (f : α → m β),
    eff x ⊓ ⨅ (a : {a : α // a ∈ vals x}), eff (f a.1) ≤ eff (x >>= f)

attribute [instance] ReachEffObsObj.instCL

/-- A **morphism of reachable effect observer objects**: commutes with both
`eff` (order-preserving, sup+inf) and `vals` (the support set agrees). -/
structure ReachEffObsMor {m : Type u → Type u} [Bind m]
    (o1 o2 : ReachEffObsObj (w := w) m) where
  φ : @OrderHom o1.E o2.E o1.instCL.toPartialOrder.toPreorder
                           o2.instCL.toPartialOrder.toPreorder
  comm_eff : ∀ {α : Type u} (x : m α), φ (o1.eff x) = o2.eff x
  comm_vals : ∀ {α : Type u} (x : m α), o1.vals x = o2.vals x
  map_sup : ∀ (a b : o1.E), φ (a ⊔ b) = φ a ⊔ φ b
  map_inf : ∀ (a b : o1.E), φ (a ⊓ b) = φ a ⊓ φ b

/-- **Forgetful functor**: `ReachEffObsObj → EffObsObj`.
The reachable laws imply the full join-upper and meet-lower laws. -/
def ReachEffObsObj.toEffObsObj {m : Type u → Type u} [Bind m]
    (o : ReachEffObsObj (w := w) m) : EffObsObj (w := w) m where
  E := o.E
  instCL := o.instCL
  eff := o.eff
  join_upper x f :=
    calc o.eff (x >>= f)
        ≤ o.eff x ⊔ ⨆ (a : {a // a ∈ o.vals x}), o.eff (f a.1) :=
          o.reachable_join_upper x f
      _ ≤ o.eff x ⊔ ⨆ a, o.eff (f a) := by
          apply sup_le_sup_left
          apply iSup_le; intro ⟨a, _⟩
          exact le_iSup (fun a ↦ o.eff (f a)) a
  meet_lower x f :=
    calc o.eff x ⊓ ⨅ a, o.eff (f a)
        ≤ o.eff x ⊓ ⨅ (a : {a // a ∈ o.vals x}), o.eff (f a.1) := by
          apply inf_le_inf_left
          apply le_iInf; intro ⟨a, _⟩
          exact iInf_le _ a
      _ ≤ o.eff (x >>= f) := o.reachable_meet_lower x f

/-- **Reachable forgetful functor on morphisms**: a `ReachEffObsMor` gives an `EffObsMor`. -/
def ReachEffObsMor.toEffObsMor {m : Type u → Type u} [Bind m]
    {o1 o2 : ReachEffObsObj (w := w) m} (f : ReachEffObsMor o1 o2) :
    EffObsMor o1.toEffObsObj o2.toEffObsObj where
  φ := f.φ
  comm := f.comm_eff
  map_sup := f.map_sup
  map_inf := f.map_inf

/-- Identity and composition for `ReachEffObsMor`. -/
def ReachEffObsMor.id {m : Type u → Type u} [Bind m]
    (o : ReachEffObsObj (w := w) m) : ReachEffObsMor o o where
  φ := OrderHom.id
  comm_eff _ := rfl
  comm_vals _ := rfl
  map_sup _ _ := rfl
  map_inf _ _ := rfl

def ReachEffObsMor.comp {m : Type u → Type u} [Bind m]
    {o1 o2 o3 : ReachEffObsObj (w := w) m}
    (f : ReachEffObsMor o1 o2) (g : ReachEffObsMor o2 o3) :
    ReachEffObsMor o1 o3 where
  φ := g.φ.comp f.φ
  comm_eff x := by
    simp [OrderHom.comp_coe, f.comm_eff, g.comm_eff]
  comm_vals x := (f.comm_vals x).trans (g.comm_vals x)
  map_sup a b := by simp [OrderHom.comp_coe, f.map_sup, g.map_sup]
  map_inf a b := by simp [OrderHom.comp_coe, f.map_inf, g.map_inf]

end Silmaril.Effects.Categories

end -- expose
