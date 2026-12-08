module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Set.Lattice.Image

/-!
# Weighted observers

A weighted observer assigns a set of value–weight pairs to each computation.
Bind multiplies the weight of the first computation on the left of the
continuation weight. Exact observers preserve this union, and lax observers
bound the bind output from above by it.
-/

@[expose] public section

namespace Silmaril.Effects.Weighted

universe u

/-! ## Core maps -/

/-- A map from computations to sets of weighted outcomes. -/
structure WeightedValsMap (m : Type u → Type u) (W : Type u) where
  wobs : ∀ {α : Type u}, m α → Set (α × W)

/-! ## The bind union -/

/-- The predicted outcomes of bind are given by the union
`⋃ (a,u) ∈ sw, {(b, u*v) | (b,v) ∈ F a}`. -/
def weightedBindUnion {W : Type u} [Mul W] {α β : Type u}
    (sw : Set (α × W)) (F : α → Set (β × W)) : Set (β × W) :=
  ⋃ p ∈ sw, (fun bv : β × W ↦ (bv.1, p.2 * bv.2)) '' F p.1

/-- Singleton outcomes record the first weight on the left. -/
theorem weightedBindUnion_singleton {W α β : Type u} [Mul W]
    (a : α) (b : β) (w v : W) :
    weightedBindUnion {(a, w)} (fun _ ↦ {(b, v)}) = {(b, w * v)} := by
  simp [weightedBindUnion]

/-! ## Pure and bind laws -/

/-- Pure singleton law. -/
structure WeightedPureObserver (m : Type u → Type u) (W : Type u)
    [Monoid W] [Pure m] extends WeightedValsMap m W where
  pure_wobs : ∀ {α : Type u} (a : α), wobs (pure a) = {(a, 1)}

/-- Exact bind law. -/
structure ExactWeightedObserver (m : Type u → Type u) (W : Type u)
    [Monoid W] [Monad m] extends WeightedPureObserver m W where
  bind_exact : ∀ {α β : Type u} (x : m α) (f : α → m β),
    wobs (x >>= f) = weightedBindUnion (wobs x) (fun a ↦ wobs (f a))

/-- Lax bind law (upper inclusion only). -/
structure LaxWeightedObserver (m : Type u → Type u) (W : Type u)
    [Monoid W] [Monad m] extends WeightedPureObserver m W where
  bind_lax : ∀ {α β : Type u} (x : m α) (f : α → m β),
    wobs (x >>= f) ⊆ weightedBindUnion (wobs x) (fun a ↦ wobs (f a))

/-! ## Forgetting weights -/

/-- Project out the weight to get a plain reachable-values map. -/
def WeightedValsMap.forget {m : Type u → Type u} {W : Type u}
    (obs : WeightedValsMap m W) {α : Type u} (x : m α) : Set α :=
  Prod.fst '' obs.wobs x

/-! ## Reindexing weights -/

/-- Direct image along a monoid homomorphism preserves weighted bind. -/
theorem weightedBindUnion_map_hom
    {W V : Type u} [Monoid W] [Monoid V] (φ : W →* V)
    {α β : Type u} (sw : Set (α × W)) (F : α → Set (β × W)) :
    (fun aw : β × W ↦ (aw.1, φ aw.2)) '' weightedBindUnion sw F =
    weightedBindUnion ((fun aw : α × W ↦ (aw.1, φ aw.2)) '' sw)
      (fun a ↦ (fun bw : β × W ↦ (bw.1, φ bw.2)) '' F a) := by
  simp only [weightedBindUnion, Set.image_iUnion, Set.biUnion_image, Set.image_image, map_mul]

/-- Reindex the underlying map along any function. -/
def WeightedValsMap.reindex {m : Type u → Type u} {W V : Type u}
    (obs : WeightedValsMap m W) (φ : W → V) : WeightedValsMap m V where
  wobs x := (fun aw : _ × W ↦ (aw.1, φ aw.2)) '' obs.wobs x

/-- Direct image along a monoid homomorphism preserves the lax bind law. -/
def LaxWeightedObserver.reindexByHom {m : Type u → Type u} {W V : Type u}
    [Monoid W] [Monoid V] [Monad m]
    (obs : LaxWeightedObserver m W) (φ : W →* V) : LaxWeightedObserver m V where
  wobs x := (fun aw : _ × W ↦ (aw.1, φ aw.2)) '' obs.wobs x
  pure_wobs a := by simp [obs.pure_wobs, map_one]
  bind_lax x f := by
    rw [← weightedBindUnion_map_hom]
    exact Set.image_mono (obs.bind_lax x f)

/-- Direct image along a monoid homomorphism preserves the exact bind law. -/
def ExactWeightedObserver.reindexByHom {m : Type u → Type u} {W V : Type u}
    [Monoid W] [Monoid V] [Monad m]
    (obs : ExactWeightedObserver m W) (φ : W →* V) : ExactWeightedObserver m V where
  wobs x := (fun aw : _ × W ↦ (aw.1, φ aw.2)) '' obs.wobs x
  pure_wobs a := by simp [obs.pure_wobs, map_one]
  bind_exact x f := by
    rw [obs.bind_exact]
    exact weightedBindUnion_map_hom φ _ _

/-! ## The nondeterministic writer monad -/

/-- The nondeterministic writer monad has values in `Set (α × W)`. -/
def WriterSetM (W : Type u) (α : Type u) : Type u := Set (α × W)

instance instWriterSetMMonad (W : Type u) [Monoid W] : Monad (WriterSetM W) where
  pure a := ({(a, 1)} : Set (_ × W))
  bind x f := weightedBindUnion x f

/-- The identity law for the initial weight. -/
theorem weightedBindUnion_pure_left {W α β : Type u} [Monoid W]
    (a : α) (F : α → Set (β × W)) :
    weightedBindUnion {(a, 1)} F = F a := by
  simp [weightedBindUnion]

/-- Continuing with a pure result leaves each weight unchanged. -/
theorem weightedBindUnion_pure_right {W α : Type u} [Monoid W] (s : Set (α × W)) :
    weightedBindUnion s (fun a ↦ {(a, 1)}) = s := by
  simp [weightedBindUnion, Set.biUnion_of_singleton]

/-- Reassociating bind preserves the order of the three factors. -/
theorem weightedBindUnion_assoc {W α β γ : Type u} [Monoid W]
    (s : Set (α × W)) (F : α → Set (β × W)) (G : β → Set (γ × W)) :
    weightedBindUnion (weightedBindUnion s F) G =
      weightedBindUnion s (fun a ↦ weightedBindUnion (F a) G) := by
  simp only [weightedBindUnion, Set.biUnion_iUnion, Set.biUnion_image,
    Set.image_iUnion, Set.image_image, mul_assoc]

instance (W : Type u) [Monoid W] : LawfulMonad (WriterSetM W) := LawfulMonad.mk'
  (id_map := weightedBindUnion_pure_right)
  (pure_bind := weightedBindUnion_pure_left)
  (bind_assoc := weightedBindUnion_assoc)

/-- The identity is an exact observer of the nondeterministic writer monad. -/
def writerSetMExactObs (W : Type u) [Monoid W] :
    ExactWeightedObserver (WriterSetM W) W where
  wobs x := x
  pure_wobs _ := rfl
  bind_exact _ _ := rfl

end Silmaril.Effects.Weighted

end -- expose
