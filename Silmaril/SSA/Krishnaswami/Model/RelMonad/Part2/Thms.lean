module

public import Silmaril.SSA.Krishnaswami.Model.RelMonad.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Model.RelMonad.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RelMonad.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

theorem mem_powerset_bind {Δ A B : Type u} (f : Δ ⟶ Set A) (g : Δ ⊗ A ⟶ Set B) (d : Δ) (b : B) :
    @Membership.mem B (Set B) _ (powersetStrong.bind f g d) b ↔ ∃ a, a ∈ f d ∧ b ∈ g (d, a) :=
  proof_mem_powerset_bind f g d b

open Distributive in
/-- The powerset monad, with reachability as its dagger, is a strong Elgot monad. -/
def powerset : StrongElgotMonad (Type u) where
  toStrongMonad := powersetStrong
  dagger f := powersetDagger f
  fixpoint := by exact @proof_powerset_fixpoint
  naturality := by exact @proof_powerset_naturality
  codiagonal := by exact @proof_powerset_codiagonal
  uniformity := by exact @proof_powerset_uniformity
  strength := by exact @proof_powerset_strength

/-! ## The relational indexed Elgot Freyd category arises from the powerset monad -/

/-- The indexed Elgot Freyd category of the powerset monad
(`StrongElgotMonad.toIndexedElgotFreyd`, Proposition 1.9) is the relational one,
`TypeModel.rel`, up to the bijection between functions
`Δ → Set A` and morphisms `Δ ⟶ Set A` of the category of types: the bijection commutes with
reindexing, pure maps, sequencing and case analysis. -/
def relEquiv :
    (rel.{u}).toIndexedFreyd.Equiv (powerset.{u}).toIndexedElgotFreyd.toIndexedFreyd where
  fwd f := ↾f
  inv {Δ A} (f : Δ ⟶ Set A) := fun d => f d
  inv_fwd _ := rfl
  fwd_inv _ := rfl
  fwd_reidx _ _ := rfl
  fwd_pure _ := rfl
  fwd_bind f g := by
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun d => Set.ext fun b => ?_
    exact (mem_powerset_bind (↾f) (↾g) d b).symm
  fwd_case _ _ := rfl

end TypeModel

end SSA
