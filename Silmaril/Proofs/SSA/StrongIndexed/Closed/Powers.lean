module

public import Silmaril.SSA.StrongIndexed.Closed.Arrows
import Silmaril.Proofs.SSA.StrongIndexed.Closed.Linear

public section

namespace Silmaril.SSA.StrongIndexed.Closed.Proofs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (StrongMonad)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
open MonoidalClosed
variable [MonoidalClosed V] {T : StrongMonad V} {Γ A : V} {P Q : T.toMonad.Algebra}


theorem power_assoc (A : V) (Q : T.toMonad.Algebra) :
    let act := curry (extend Q ((ihom.ev A).app Q.A))
    T.μ.app _ ≫ act = T.map act ≫ act := by
  dsimp only
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry]
  have h := extend_linear ((ihom.ev A).app Q.A) (Q := Q)
  change A ◁ T.μ.app _ ≫ extend Q _ = extend Q (extend Q _) at h
  rw [h]
  unfold extend
  rw [T.whiskerLeft_map_str_assoc, ← Functor.map_comp_assoc, whiskerLeft_curry_ihom_ev_app]

omit [MonoidalClosed V] in
theorem power_linear {K : T.toMonad.Algebra} (e : A ⊗ K.A ⟶ Q.A) (h : Linear K Q e)
    (inj : ∀ (X : V), Function.Injective (fun f : X ⟶ K.A => A ◁ f ≫ e))
    (f : Γ ⊗ P.A ⟶ K.A) :
    Linear P K f ↔ Linear P Q (nest f e) := by
  rw [Linear, Linear, extend_nest f e h, nest, nest, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, cancel_epi]
  exact (inj _).eq_iff.symm

end Silmaril.SSA.StrongIndexed.Closed.Proofs
