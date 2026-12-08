module

public import Silmaril.Semantics.Effects.Weighted.Defs

/-!
# Theorems about Weighted Observers

## Results

1. **Forget-weight naturality**:
   - `WeightedPureObserver.forget_pure`: `Prod.fst '' wobs(pure a) = {a}`.
   - `LaxWeightedObserver.forget_bind_lax`: `Prod.fst '' wobs(x >>= f) ⊆ ⋃ a ∈ Prod.fst '' wobs x, Prod.fst '' wobs(f a)`. No commutativity of `W` used.
   - `ExactWeightedObserver.forget_bind_exact`: equality version.

2. **Monoid hom identity and composition**:
   - `ExactWeightedObserver.reindexByHom_id`: reindexing by `id` fixes the observer.
   - `ExactWeightedObserver.reindexByHom_comp`: reindexing composes.
   - Lax variants likewise.

3. **Exact observer = monad morphism to WriterSetM**:
   - `ExactWeightedObserver.isMonadMorphism`: the two laws are exactly the
     monad morphism conditions `m → WriterSetM W`.
-/

@[expose] public section

namespace Silmaril.Effects.Weighted

universe u

/-! ## Forget-weight naturality -/

/-- Forgetting weights respects pure: `Prod.fst '' wobs(pure a) = {a}`. -/
theorem WeightedPureObserver.forget_pure
    {m : Type u → Type u} [Pure m] {W : Type u} [Monoid W]
    (obs : WeightedPureObserver m W) {α : Type u} (a : α) :
    obs.toWeightedValsMap.forget (pure a) = {a} := by
  simp [WeightedValsMap.forget, obs.pure_wobs]

/-- Forgetting weights is lax-natural for bind.
No commutativity of `W` required. -/
theorem LaxWeightedObserver.forget_bind_lax
    {m : Type u → Type u} [Monad m] {W : Type u} [Monoid W]
    (obs : LaxWeightedObserver m W) {α β : Type u} (x : m α) (f : α → m β) :
    obs.toWeightedValsMap.forget (x >>= f) ⊆
      ⋃ a ∈ obs.toWeightedValsMap.forget x, obs.toWeightedValsMap.forget (f a) := by
  intro b hb
  -- hb : b ∈ Prod.fst '' wobs(x >>= f)
  simp only [WeightedValsMap.forget, Set.mem_image] at hb
  obtain ⟨⟨b', w⟩, hbw, rfl⟩ := hb
  -- hbw : (b, w) ∈ wobs(x >>= f); we use bind_lax
  have hbind := obs.bind_lax x f hbw
  simp only [weightedBindUnion, Set.mem_iUnion, Set.mem_image] at hbind
  obtain ⟨⟨a, u⟩, hau, ⟨b'', v⟩, hb''v, hbeq⟩ := hbind
  simp only [Prod.mk.injEq] at hbeq
  obtain ⟨rfl, _⟩ := hbeq  -- b'' = b (and _ : w = u * v, unused)
  -- Now: hau : (a, u) ∈ wobs(x), hb''v : (b, v) ∈ wobs(f a)
  simp only [Set.mem_iUnion, WeightedValsMap.forget]
  exact ⟨a, ⟨⟨a, u⟩, hau, rfl⟩, ⟨b, v⟩, hb''v, rfl⟩

/-- Forgetting weights is exactly natural for exact bind. -/
theorem ExactWeightedObserver.forget_bind_exact
    {m : Type u → Type u} [Monad m] {W : Type u} [Monoid W]
    (obs : ExactWeightedObserver m W) {α β : Type u} (x : m α) (f : α → m β) :
    obs.toWeightedValsMap.forget (x >>= f) =
      ⋃ a ∈ obs.toWeightedValsMap.forget x, obs.toWeightedValsMap.forget (f a) := by
  ext b
  simp only [WeightedValsMap.forget, Set.mem_image, Set.mem_iUnion]
  rw [obs.bind_exact]
  simp only [weightedBindUnion, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨⟨b', w⟩, ⟨⟨a, u⟩, hau, ⟨b'', v⟩, hb''v, hbweq⟩, hbeq⟩
    simp only [Prod.mk.injEq] at hbweq hbeq
    obtain ⟨rfl, _⟩ := hbweq
    obtain ⟨rfl, _⟩ := hbeq
    exact ⟨a, ⟨⟨a, u⟩, hau, rfl⟩, ⟨b, v⟩, hb''v, rfl⟩
  · rintro ⟨a, ⟨⟨a', u⟩, hau, haeq⟩, ⟨b', v⟩, hb'v, hbeq⟩
    simp only [Prod.mk.injEq] at haeq hbeq
    obtain ⟨rfl, _⟩ := haeq
    obtain ⟨rfl, _⟩ := hbeq
    exact ⟨⟨b, u * v⟩, ⟨⟨a, u⟩, hau, ⟨b, v⟩, hb'v, rfl⟩, rfl⟩

/-! ## Monoid hom identity and composition -/

/-- Reindexing by `MonoidHom.id W` is the identity on exact observers. -/
theorem ExactWeightedObserver.reindexByHom_id
    {m : Type u → Type u} [Monad m] {W : Type u} [Monoid W]
    (obs : ExactWeightedObserver m W) :
    (obs.reindexByHom (MonoidHom.id W)).wobs = obs.wobs := by
  ext α x ⟨a, w⟩
  simp [ExactWeightedObserver.reindexByHom, Set.mem_image, MonoidHom.id]

/-- Reindexing by a composition of monoid homs composes on exact observers. -/
theorem ExactWeightedObserver.reindexByHom_comp
    {m : Type u → Type u} [Monad m] {W V X : Type u} [Monoid W] [Monoid V] [Monoid X]
    (obs : ExactWeightedObserver m W) (φ : W →* V) (ψ : V →* X) :
    (obs.reindexByHom (ψ.comp φ)).wobs = ((obs.reindexByHom φ).reindexByHom ψ).wobs := by
  ext α x ⟨a, z⟩
  simp [ExactWeightedObserver.reindexByHom, Set.mem_image, MonoidHom.comp_apply]

/-- Reindexing by `MonoidHom.id W` is the identity on lax observers. -/
theorem LaxWeightedObserver.reindexByHom_id
    {m : Type u → Type u} [Monad m] {W : Type u} [Monoid W]
    (obs : LaxWeightedObserver m W) :
    (obs.reindexByHom (MonoidHom.id W)).wobs = obs.wobs := by
  ext α x ⟨a, w⟩
  simp [LaxWeightedObserver.reindexByHom, Set.mem_image, MonoidHom.id]

/-- Reindexing by composition composes on lax observers. -/
theorem LaxWeightedObserver.reindexByHom_comp
    {m : Type u → Type u} [Monad m] {W V X : Type u} [Monoid W] [Monoid V] [Monoid X]
    (obs : LaxWeightedObserver m W) (φ : W →* V) (ψ : V →* X) :
    (obs.reindexByHom (ψ.comp φ)).wobs = ((obs.reindexByHom φ).reindexByHom ψ).wobs := by
  ext α x ⟨a, z⟩
  simp [LaxWeightedObserver.reindexByHom, Set.mem_image, MonoidHom.comp_apply]

/-! ## Exact observer as monad morphism to WriterSetM -/

/-- An exact weighted observer commutes with bind:
`wobs (x >>= f) = wobs x >>= (wobs ∘ f)` (in `WriterSetM W`).
This is the bind half of the monad morphism condition. -/
theorem ExactWeightedObserver.bind_comm
    {m : Type u → Type u} [Monad m] {W : Type u} [Monoid W]
    (obs : ExactWeightedObserver m W) {α β : Type u} (x : m α) (f : α → m β) :
    obs.wobs (x >>= f) =
      (obs.wobs x >>= (fun a ↦ obs.wobs (f a)) : WriterSetM W β) :=
  obs.bind_exact x f

/-- An exact weighted observer commutes with pure:
`wobs (pure a) = pure a` (in `WriterSetM W`). -/
theorem ExactWeightedObserver.pure_comm
    {m : Type u → Type u} [Monad m] {W : Type u} [Monoid W]
    (obs : ExactWeightedObserver m W) {α : Type u} (a : α) :
    obs.wobs (pure a) = (pure a : WriterSetM W α) :=
  obs.pure_wobs a

end Silmaril.Effects.Weighted

end -- expose
