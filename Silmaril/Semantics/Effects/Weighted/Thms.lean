module

public import Silmaril.Semantics.Effects.Weighted.Defs

/-!
# Theorems about Weighted Observers

Projecting to values preserves the bind union. Reindexing by monoid
homomorphisms respects identities and composition. An exact observer
preserves pure and bind into the lawful monad `WriterSetM W`.
-/

@[expose] public section

namespace Silmaril.Effects.Weighted

universe u

/-! ## Projection to values -/

/-- Projection to values commutes with bind even for an arbitrary multiplication. -/
theorem weightedBindUnion_fst {W α β : Type u} [Mul W]
    (s : Set (α × W)) (F : α → Set (β × W)) :
    Prod.fst '' weightedBindUnion s F = ⋃ a ∈ Prod.fst '' s, Prod.fst '' F a := by
  simp only [weightedBindUnion, Set.image_iUnion, Set.image_image, Set.biUnion_image]

/-- Projection preserves pure. -/
theorem WeightedPureObserver.forget_pure
    {m : Type u → Type u} [Pure m] {W : Type u} [Monoid W]
    (obs : WeightedPureObserver m W) {α : Type u} (a : α) :
    obs.toWeightedValsMap.forget (pure a) = {a} := by
  simp [WeightedValsMap.forget, obs.pure_wobs]

/-- Projection preserves the upper bound on bind. -/
theorem LaxWeightedObserver.forget_bind_lax
    {m : Type u → Type u} [Monad m] {W : Type u} [Monoid W]
    (obs : LaxWeightedObserver m W) {α β : Type u} (x : m α) (f : α → m β) :
    obs.toWeightedValsMap.forget (x >>= f) ⊆
      ⋃ a ∈ obs.toWeightedValsMap.forget x, obs.toWeightedValsMap.forget (f a) := by
  unfold WeightedValsMap.forget
  rw [← weightedBindUnion_fst]
  exact Set.image_mono (obs.bind_lax x f)

/-- Projection preserves the exact bind law. -/
theorem ExactWeightedObserver.forget_bind_exact
    {m : Type u → Type u} [Monad m] {W : Type u} [Monoid W]
    (obs : ExactWeightedObserver m W) {α β : Type u} (x : m α) (f : α → m β) :
    obs.toWeightedValsMap.forget (x >>= f) =
      ⋃ a ∈ obs.toWeightedValsMap.forget x, obs.toWeightedValsMap.forget (f a) := by
  rw [WeightedValsMap.forget, obs.bind_exact, weightedBindUnion_fst]
  rfl

/-! ## Monoid hom identity and composition -/

/-- Reindexing by `MonoidHom.id W` is the identity on exact observers. -/
theorem ExactWeightedObserver.reindexByHom_id
    {m : Type u → Type u} [Monad m] {W : Type u} [Monoid W]
    (obs : ExactWeightedObserver m W) :
    @(obs.reindexByHom (MonoidHom.id W)).wobs = @obs.wobs := by
  funext α x
  simp [ExactWeightedObserver.reindexByHom]

/-- Reindexing by a composition of monoid homs composes on exact observers. -/
theorem ExactWeightedObserver.reindexByHom_comp
    {m : Type u → Type u} [Monad m] {W V X : Type u} [Monoid W] [Monoid V] [Monoid X]
    (obs : ExactWeightedObserver m W) (φ : W →* V) (ψ : V →* X) :
    @(obs.reindexByHom (ψ.comp φ)).wobs = @((obs.reindexByHom φ).reindexByHom ψ).wobs := by
  funext α x
  simp [ExactWeightedObserver.reindexByHom, Set.image_image]

/-- Reindexing by `MonoidHom.id W` is the identity on lax observers. -/
theorem LaxWeightedObserver.reindexByHom_id
    {m : Type u → Type u} [Monad m] {W : Type u} [Monoid W]
    (obs : LaxWeightedObserver m W) :
    @(obs.reindexByHom (MonoidHom.id W)).wobs = @obs.wobs := by
  funext α x
  simp [LaxWeightedObserver.reindexByHom]

/-- Reindexing by composition composes on lax observers. -/
theorem LaxWeightedObserver.reindexByHom_comp
    {m : Type u → Type u} [Monad m] {W V X : Type u} [Monoid W] [Monoid V] [Monoid X]
    (obs : LaxWeightedObserver m W) (φ : W →* V) (ψ : V →* X) :
    @(obs.reindexByHom (ψ.comp φ)).wobs = @((obs.reindexByHom φ).reindexByHom ψ).wobs := by
  funext α x
  simp [LaxWeightedObserver.reindexByHom, Set.image_image]

/-! ## Exact observer as monad morphism to WriterSetM -/

/-- An exact weighted observer preserves bind into `WriterSetM W`. -/
theorem ExactWeightedObserver.bind_comm
    {m : Type u → Type u} [Monad m] {W : Type u} [Monoid W]
    (obs : ExactWeightedObserver m W) {α β : Type u} (x : m α) (f : α → m β) :
    obs.wobs (x >>= f) =
      Bind.bind (m := WriterSetM W) (obs.wobs x) (fun a ↦ obs.wobs (f a)) :=
  obs.bind_exact x f

/-- An exact weighted observer preserves pure into `WriterSetM W`. -/
theorem ExactWeightedObserver.pure_comm
    {m : Type u → Type u} [Monad m] {W : Type u} [Monoid W]
    (obs : ExactWeightedObserver m W) {α : Type u} (a : α) :
    obs.wobs (pure a) = (pure a : WriterSetM W α) :=
  obs.pure_wobs a

end Silmaril.Effects.Weighted

end -- expose
