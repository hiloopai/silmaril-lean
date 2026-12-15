module

public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms
public import Silmaril.SSA.Krishnaswami.Cat.MonadFreyd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RelMonad.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The powerset monad is a strong Elgot monad (an instance of proofs.md §1.8–§1.9)

On the category of types, the powerset monad `Set` with its usual strength is a strong Elgot
monad (`TypeModel.powerset`): the dagger of `f : X → Set (Y ⊕ X)` relates `x` to the exits `y`
reachable from `x` by a finite run of `f` (`TypeModel.Reach`).

The indexed Elgot Freyd category that Proposition 1.9 (`StrongElgotMonad.toIndexedElgotFreyd`)
assigns to it is the relational one, `TypeModel.rel` of `SSA/Model/Rel.lean`, up to the bijection
between functions `Δ → Set A` and morphisms `Δ ⟶ Set A` of the category of types
(`TypeModel.relEquiv`, `TypeModel.relEquiv_iter`).  So `TypeModel.rel` arises from a strong Elgot
monad, and the axioms of `StrongElgotMonad` are consistent and not degenerate.
-/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

/-! ## Reachability -/

section Reach

variable {Δ X X' Y Z : Type u}

/-- `Reach f x y`: some finite run of the loop body `f`, started in state `x`, exits with `y`. -/
inductive Reach (f : X → Set (Y ⊕ X)) : X → Y → Prop
  | done {x : X} {y : Y} : Sum.inl y ∈ f x → Reach f x y
  | step {x x' : X} {y : Y} : Sum.inr x' ∈ f x → Reach f x' y → Reach f x y

end Reach

/-! ## The powerset monad -/

theorem sUnion_singleton' {X : Type u} (s : Set X) : ⋃₀ ({s} : Set (Set X)) = s := by
  ext x
  exact ⟨fun ⟨_, e, hx⟩ => Set.mem_singleton_iff.1 e ▸ hx, fun hx => ⟨s, rfl, hx⟩⟩

theorem sUnion_image_image {X Y : Type u} (f : X → Y) (S : Set (Set X)) :
    ⋃₀ ((fun s => f '' s) '' S) = f '' ⋃₀ S := by
  ext y
  exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, x, hx, e⟩ => ⟨x, ⟨s, hs, hx⟩, e⟩,
    fun ⟨x, ⟨s, hs, hx⟩, e⟩ => ⟨_, ⟨s, hs, rfl⟩, x, hx, e⟩⟩

theorem sUnion_image_sUnion {X : Type u} (S : Set (Set (Set X))) :
    ⋃₀ ((fun s => ⋃₀ s) '' S) = ⋃₀ ⋃₀ S := by
  ext x
  exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, t, ht, hx⟩ => ⟨t, ⟨s, hs, ht⟩, hx⟩,
    fun ⟨t, ⟨s, hs, ht⟩, hx⟩ => ⟨_, ⟨s, hs, rfl⟩, t, ht, hx⟩⟩

theorem sUnion_image_singleton {X : Type u} (s : Set X) :
    ⋃₀ ((fun x => ({x} : Set X)) '' s) = s := by
  ext x
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hx⟩ => Set.mem_singleton_iff.1 hx ▸ hy,
    fun hx => ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩

/-- The powerset monad on the category of types: `T X = Set X`, `η x = {x}`, `μ S = ⋃₀ S`. -/
def powersetMonad : Monad (Type u) where
  obj X := Set X
  map f := ↾fun s => f '' s
  map_id X := by
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun s => ?_
    exact Set.image_id s
  map_comp f g := by
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun s => ?_
    exact Set.image_comp g f s
  η :=
    { app X := ↾fun x => ({x} : Set X)
      naturality := by
        intro X Y f
        refine ConcreteCategory.hom_ext (C := Type u) _ _ fun x => ?_
        exact (Set.image_singleton (f := f) (a := x)).symm }
  μ :=
    { app X := ↾fun S => ⋃₀ S
      naturality := by
        intro X Y f
        refine ConcreteCategory.hom_ext (C := Type u) _ _ fun S => ?_
        exact sUnion_image_image f S }
  assoc X := by
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun S => ?_
    exact sUnion_image_sUnion S
  left_unit X := by
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun s => ?_
    exact sUnion_singleton' s
  right_unit X := by
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun s => ?_
    exact sUnion_image_singleton s

/-- The strength of the powerset monad: `(d, s) ↦ {(d, x) | x ∈ s}`. -/
def powersetStr (Δ X : Type u) : Δ ⊗ Set X ⟶ Set (Δ ⊗ X) :=
  ↾fun p : Δ × Set X => {q : Δ × X | q.1 = p.1 ∧ q.2 ∈ p.2}

/-! ## The Elgot structure -/

/-- The dagger of the powerset monad: `f† x` is the set of exits reachable from `x` by a finite
run of `f`. -/
def powersetDagger {X Y : Type u} (f : X ⟶ Set (Y ⊕ X)) : X ⟶ Set Y :=
  ↾fun x => {y | Reach (fun x => f x) x y}

end TypeModel

end SSA
