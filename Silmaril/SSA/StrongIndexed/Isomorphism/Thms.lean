module

public import Silmaril.SSA.StrongIndexed.Isomorphism.Defs
import Silmaril.Proofs.SSA.StrongIndexed.Isomorphism.Compatibility

/-!
# Recovering the monad isomorphism

New uniqueness result for Neel Krishnaswami's *ssa-v2*, `notes/proofs.md`
§§8.2, 8.10. Every indexed Freyd equivalence induces a Mathlib monad
isomorphism respecting strength. An iteration-preserving equivalence also
respects ordinary dagger.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed

open CategoryTheory MonoidalCategory
open _root_.SSA (Distributive Model StrongMonad StrongElgotMonad IterOn)
open scoped _root_.SSA

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {M : Model V} {T : StrongMonad V} (e : M.Kd.Equiv T.toIndexedFreyd) {A B : V}

/-- Recover the monad isomorphism from the forward and inverse maps on
indexed computations. Its components are fixed by `fwd_eq`. -/
def monadIso : (direct M).toMonad ≅ T.toMonad :=
  MonadIso.mk (NatIso.ofComponents (componentIso e) (by exact fun f => Proofs.component_natural e f))
    (by exact Proofs.component_unit e) (by exact Proofs.component_mul e)

theorem monadIso_app (A : V) : (monadIso e).hom.app A = component e A := rfl

theorem monadIso_strength (Γ A : V) :
    (direct M).str Γ A ≫ (monadIso e).hom.app (Γ ⊗ A) =
      Γ ◁ (monadIso e).hom.app A ≫ T.str Γ A :=
  Proofs.component_strength e Γ A

theorem monadIso_ext (g : M.Kd.Hom A B) :
    (direct M).ext g ≫ (monadIso e).hom.app B =
      (monadIso e).hom.app A ≫ T.ext (g ≫ (monadIso e).hom.app B) :=
  Proofs.component_ext e g

/-- Recover unparameterized iteration from the indexed agreement. -/
theorem monadIso_dagger {L : StrongElgotMonad V} (e : M.Kd.Equiv L.toStrongMonad.toIndexedFreyd)
    (it : IterOn M.Kd)
    (pres : ∀ {Γ X Y : V} (g : M.Kd.Hom (Γ ⊗ X) (Y ⊕ₒ X)),
      e.fwd (it.iter g) = L.toIndexedElgotFreyd.iter (e.fwd g))
    (f : M.Kd.Hom A (B ⊕ₒ A)) :
    (withIteration M it).dagger f ≫ (monadIso e).hom.app B =
      L.dagger (f ≫ (monadIso e).hom.app (B ⊕ₒ A)) :=
  Proofs.component_dagger e it pres f

end Silmaril.SSA.StrongIndexed
