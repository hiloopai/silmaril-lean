module

public import Silmaril.SSA.StrongIndexed.Thms

/-!
# Comparing represented computations

A comparison on every context determines a map of representing objects
by applying it to the generic computation (the identity).
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed

open CategoryTheory
open _root_.SSA (Distributive Model StrongMonad)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {M : Model V} {T : StrongMonad V} (e : M.Kd.Equiv T.toIndexedFreyd)

/-- The Yoneda component of the indexed comparison. -/
def component (A : V) : (direct M).obj A ⟶ T.obj A := e.fwd (A := A) (𝟙 _)

theorem fwd_eq {Δ A : V} (f : M.Kd.Hom Δ A) : e.fwd f = f ≫ component e A := by
  have h := e.fwd_reidx f (𝟙 ((direct M).obj A) : M.Kd.Hom _ A)
  change e.fwd (f ≫ 𝟙 _) = f ≫ component e A at h
  erw [Category.comp_id] at h; exact h

/-- The inverse is obtained by the same construction in the other direction. -/
def componentIso (A : V) : (direct M).obj A ≅ T.obj A where
  hom := component e A
  inv := e.inv (A := A) (𝟙 _)
  hom_inv_id := by
    apply e.fwd_injective (A := A)
    change e.fwd (M.Kd.reidx (component e A) (e.inv (𝟙 _))) = component e A
    erw [e.fwd_reidx, e.fwd_inv, T.toIndexedFreyd_reidx, Category.comp_id]
  inv_hom_id := (fwd_eq e _).symm.trans (e.fwd_inv _)

end Silmaril.SSA.StrongIndexed
