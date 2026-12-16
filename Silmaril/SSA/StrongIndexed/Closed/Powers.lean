module

public import Silmaril.SSA.StrongIndexed.Closed.Arrows
import Silmaril.Proofs.SSA.StrongIndexed.Closed.Linear
import Silmaril.Proofs.SSA.StrongIndexed.Closed.Powers

/-! # Pointwise algebra structure on an exponential -/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed.Closed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (StrongMonad Distributive)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
open MonoidalClosed
variable [MonoidalClosed V] {T : StrongMonad V} {Γ A : V} {P Q : T.toMonad.Algebra}

/-- The strength lifts the base exponential to an algebra. -/
@[implicit_reducible] def power (A : V) (Q : T.toMonad.Algebra) : T.toMonad.Algebra where
  A := (ihom A).obj Q.A
  a := curry (extend Q ((ihom.ev A).app Q.A))
  unit := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
    exact Proofs.extend_unit _
  assoc := by exact Proofs.power_assoc A Q

def eval (A : V) (Q : T.toMonad.Algebra) : Arr A (power A Q) Q :=
  ⟨(ihom.ev A).app Q.A, whiskerLeft_curry_ihom_ev_app _ _ _⟩

theorem linear_iff (f : Γ ⊗ P.A ⟶ Q.A) :
    Linear P Q f ↔ T.map (curry f) ≫ (power Γ Q).a = P.a ≫ curry f := by
  rw [← uncurry_injective.eq_iff, uncurry_natural_left, uncurry_natural_left, uncurry_curry]
  simp [power, Linear, extend, T.whiskerLeft_map_str_assoc, ← Functor.map_comp_assoc, eq_comm]

/-- Contextual arrows are ordinary algebra homomorphisms into a power. -/
def intoPower (Γ : V) (P Q : T.toMonad.Algebra) : Arr Γ P Q ≃ (P ⟶ power Γ Q) where
  toFun f := ⟨curry f.val, (linear_iff f.val).mp f.property⟩
  invFun f := ⟨uncurry f.f, (linear_iff _).mpr (by erw [curry_uncurry]; exact f.h)⟩
  left_inv _ := Subtype.ext (uncurry_curry _)
  right_inv _ := Monad.Algebra.Hom.ext (curry_uncurry _)

theorem linear_nest_iff (f : Γ ⊗ P.A ⟶ (power A Q).A) :
    Linear P (power A Q) f ↔ Linear P Q (nest f (eval A Q).val) :=
  Proofs.power_linear _ (eval A Q).property
    (fun _ _ _ h => uncurry_injective (by simpa only [uncurry_eq, eval] using h)) f

/-- Eliminate a power under an additional context. -/
def flatten (A Γ : V) (P Q : T.toMonad.Algebra) :
    Arr Γ P (power A Q) ≃ Arr (A ⊗ Γ) P Q :=
  Equiv.subtypeEquiv
    { toFun := fun f => nest f (eval A Q).val
      invFun := fun g => curry ((α_ A Γ P.A).inv ≫ g)
      left_inv f := by simp [nest, eval, ← uncurry_eq]
      right_inv g := by simp [nest, eval] }
    linear_nest_iff

end Silmaril.SSA.StrongIndexed.Closed
