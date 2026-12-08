module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Set.Image
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Weighted Observers over Monads

A **weighted observer** for a monad `m` and monoid `W` is a function
`wobs : ∀ {α}, m α → Set (α × W)` assigning weighted outcomes to computations.

## Laws

**Pure singleton**:  `wobs (pure a) = {(a, 1)}`
**Exact bind**:      `wobs (x >>= f) = ⋃ (a, u) ∈ wobs x, (· → (·, u * ·.2)) '' wobs (f a)`
**Lax bind** (upper inclusion only): same but `⊆` instead of `=`.

## Key constructions

- `weightedBindUnion`: the right-hand side of the bind law.
- `WeightedValsMap.forget`: forget weights via `Prod.fst ''`.
- `WeightedValsMap.reindex`: reindex weights along any function.
- `LaxWeightedObserver.reindexByHom`: monoid hom action on lax observers.
- `ExactWeightedObserver.reindexByHom`: monoid hom action on exact observers.
- `WriterSetM W`: the nondeterministic writer monad `Set (α × W)`.
-/

@[expose] public section

namespace Silmaril.Effects.Weighted

universe u

/-! ## Core maps -/

/-- A **weighted vals map**: weighted reachable outcomes; no laws. -/
structure WeightedValsMap (m : Type u → Type u) (W : Type u) where
  wobs : ∀ {α : Type u}, m α → Set (α × W)

/-! ## The bind union -/

/-- **Weighted bind union**: the target set for the exact/lax bind law.
`⋃ (a,u) ∈ sw, {(b, u*v) | (b,v) ∈ F a}`. -/
def weightedBindUnion {W : Type u} [Mul W] {α β : Type u}
    (sw : Set (α × W)) (F : α → Set (β × W)) : Set (β × W) :=
  ⋃ p ∈ sw, (fun bv : β × W ↦ (bv.1, p.2 * bv.2)) '' F p.1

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

/-! ## Monoid hom action — key commutation lemma -/

/-- A monoid hom `φ : W →* V` commutes with `weightedBindUnion`:
  `(fun (a,w) ↦ (a, φ w)) '' weightedBindUnion sw F
   = weightedBindUnion ((fun (a,w) ↦ (a,φ w)) '' sw) (fun a ↦ (fun (b,w) ↦ (b,φ w)) '' F a)`

Proof: both sides equal
  `{(b, φ u * φ v) | ∃ (a,u) ∈ sw, (b,v) ∈ F a}`.
-/
theorem weightedBindUnion_map_hom
    {W V : Type u} [Monoid W] [Monoid V] (φ : W →* V)
    {α β : Type u} (sw : Set (α × W)) (F : α → Set (β × W)) :
    (fun aw : α × W ↦ (aw.1, φ aw.2)) '' weightedBindUnion sw F =
    weightedBindUnion ((fun aw : α × W ↦ (aw.1, φ aw.2)) '' sw)
      (fun a ↦ (fun bw : β × W ↦ (bw.1, φ bw.2)) '' F a) := by
  ext ⟨b, v⟩
  simp only [Set.mem_image, weightedBindUnion, Set.mem_iUnion, Set.mem_iUnion₂]
  constructor
  · -- Forward: b ∈ image of bind union → b ∈ bind union of images
    rintro ⟨⟨b', w⟩, ⟨⟨a, u⟩, hau, ⟨b'', v'⟩, hbv, hbw⟩, hbveq⟩
    simp only [Prod.mk.injEq] at hbveq hbw
    obtain ⟨rfl, rfl⟩ := hbveq
    obtain ⟨rfl, rfl⟩ := hbw
    exact ⟨(a, φ u), ⟨⟨a, u⟩, hau, rfl⟩, (b, φ v'), ⟨⟨b, v'⟩, hbv, rfl⟩, by simp [map_mul]⟩
  · -- Backward: b ∈ bind union of images → b ∈ image of bind union
    rintro ⟨⟨a, pu⟩, ⟨⟨a', u⟩, hau, hapu⟩, ⟨b', pv⟩, ⟨⟨b'', v'⟩, hbv, hbpv⟩, hbveq⟩
    simp only [Prod.mk.injEq] at hapu hbpv hbveq
    obtain ⟨rfl, rfl⟩ := hapu
    obtain ⟨rfl, rfl⟩ := hbpv
    obtain ⟨rfl, rfl⟩ := hbveq
    exact ⟨⟨b, u * v'⟩, ⟨⟨a, u⟩, hau, ⟨b, v'⟩, hbv, rfl⟩, by simp [map_mul]⟩

/-! ## Monoid hom action on observers -/

/-- **Reindex weights** along any function (no law preservation). -/
def WeightedValsMap.reindex {m : Type u → Type u} {W V : Type u}
    (obs : WeightedValsMap m W) (φ : W → V) : WeightedValsMap m V where
  wobs x := (fun aw : _ × W ↦ (aw.1, φ aw.2)) '' obs.wobs x

/-- **Lax observer reindexed by a monoid hom**: the lax bind law transfers. -/
def LaxWeightedObserver.reindexByHom {m : Type u → Type u} {W V : Type u}
    [Monoid W] [Monoid V] [Monad m]
    (obs : LaxWeightedObserver m W) (φ : W →* V) : LaxWeightedObserver m V where
  wobs x := (fun aw : _ × W ↦ (aw.1, φ aw.2)) '' obs.wobs x
  pure_wobs a := by simp [obs.pure_wobs, map_one]
  bind_lax x f := by
    calc (fun aw : _ × W ↦ (aw.1, φ aw.2)) '' obs.wobs (x >>= f)
        ⊆ (fun aw : _ × W ↦ (aw.1, φ aw.2)) '' weightedBindUnion (obs.wobs x)
                                                (fun a ↦ obs.wobs (f a)) :=
          Set.image_subset _ (obs.bind_lax x f)
      _ = weightedBindUnion ((fun aw : _ × W ↦ (aw.1, φ aw.2)) '' obs.wobs x)
                            (fun a ↦ (fun aw : _ × W ↦ (aw.1, φ aw.2)) '' obs.wobs (f a)) :=
          weightedBindUnion_map_hom φ _ _

/-- **Exact observer reindexed by a monoid hom**: the exact bind law transfers. -/
def ExactWeightedObserver.reindexByHom {m : Type u → Type u} {W V : Type u}
    [Monoid W] [Monoid V] [Monad m]
    (obs : ExactWeightedObserver m W) (φ : W →* V) : ExactWeightedObserver m V where
  wobs x := (fun aw : _ × W ↦ (aw.1, φ aw.2)) '' obs.wobs x
  pure_wobs a := by simp [obs.pure_wobs, map_one]
  bind_exact x f := by
    rw [obs.bind_exact]
    exact weightedBindUnion_map_hom φ _ _

/-! ## The nondeterministic writer monad -/

/-- `WriterSetM W α = Set (α × W)`: pure gives `{(a,1)}`; bind is weighted union. -/
def WriterSetM (W : Type u) (α : Type u) : Type u := Set (α × W)

instance instWriterSetMMonad (W : Type u) [Monoid W] : Monad (WriterSetM W) where
  pure a := {(a, 1)}
  bind x f := weightedBindUnion x f

/-- `WriterSetM W` is its own exact weighted observer via the identity. -/
def writerSetMExactObs (W : Type u) [Monoid W] :
    ExactWeightedObserver (WriterSetM W) W where
  wobs x := x
  pure_wobs _ := rfl
  bind_exact _ _ := rfl

end Silmaril.Effects.Weighted

end -- expose
