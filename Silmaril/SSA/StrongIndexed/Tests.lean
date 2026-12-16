module

import Silmaril.SSA.StrongIndexed.Closed.Thms
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Silmaril.SSA.StrongIndexed.Families.Thms
import Silmaril.SSA.StrongIndexed.Realization.Fragments
import Silmaril.SSA.StrongIndexed.SetAlgebras.Thms
import Silmaril.SSA.StrongIndexed.SetAlgebras.Strength
import Silmaril.SSA.Krishnaswami.Model.RelMonad.Thms

namespace Silmaril.SSA.StrongIndexed

open CategoryTheory MonoidalCategory
open _root_.SSA
open scoped Families SetAlgebras

-- A non-well-pointed base. Two different computations from this
-- context cannot be distinguished by testing at global elements.
private abbrev V := Bool → Type
private def X : V := fun i => if i then Empty else Unit
private def Y : V := fun _ => Bool
private def effects : Bool → StrongElgotMonad Type := fun _ => TypeModel.powerset
private def bit (b : Bool) : X ⟶ Y := fun _ => ↾fun _ => b

example (p : 𝟙_ V ⟶ X) : False := Empty.elim (p true ())

example : (Families.elgot effects).ret (bit false) ≠ (Families.elgot effects).ret (bit true) := by
  intro eq
  have h : ({false} : Set Bool) = {true} :=
    congrArg (fun f : X ⟶ (Families.elgot effects).obj Y => f false ()) eq
  simp at h

-- The pointwise model really has both indexed operators.
example : (labelElgot (Families.setElgotModel effects)).toIndexedElgotFreyd =
    (Families.setElgotModel effects).KL :=
  labelElgot_eq _

-- Recover an enriched algebra action using only the adjunction,
-- then realize the recovered monad on the same base.
noncomputable example (N : ElgotModel V) :
    (double N.toModel).Kl.Equiv (directElgot N).toIndexedElgotFreyd.toIndexedFreyd :=
  klEquiv (directElgot N) (canonical N.toModel) (canonical_free N.toModel)

-- The generator law tests the actual legs of a colimit, at arbitrary size.
universe u
example (T : CategoryTheory.Monad (Type u)) {J : Type u} [SmallCategory J]
    (D : J ⥤ Alg T) (s : Limits.Cocone D) (j : J) (a : (D.obj j).carrier) :
    ((SetAlgebras.isColimit D).desc s).toFun (SetAlgebras.gen D j a) = (s.ι.app j).toFun a :=
  SetAlgebras.desc_gen D s j a

-- Countable coproducts pose no restriction
-- on the rank of the monad. This instance uses the full powerset functor.
example (D : Discrete ℕ ⥤ TypeModel.powerset.{0}.toMonad.Algebra) : Limits.HasColimit D :=
  letI := SetAlgebras.em_cocomplete TypeModel.powerset.{0}.toMonad
  inferInstance

-- The general coequalizer construction works even for the full powerset
-- monad. The comparison is an isomorphism of algebras on infinitely
-- many generators.
private abbrev PSet := TypeModel.powerset.{0}

example : PSet.toStrongMonad = SetAlgebras.strong PSet.toMonad :=
  SetAlgebras.strong_unique _

private theorem powersetCoequalizers : Limits.HasCoequalizers PSet.toMonad.Algebra :=
  letI := SetAlgebras.em_cocomplete PSet.toMonad
  inferInstance

attribute [local instance] powersetCoequalizers

noncomputable example :
    PSet.toMonad.free.obj ℕ ≅ Closed.copower ℕ (Closed.one PSet.toStrongMonad) :=
  Closed.freeIso PSet.toStrongMonad ℕ

-- Both ends are actual Mathlib monads. Test the dual comparison
-- and ordinary iteration for this construction.
private noncomputable abbrev eL :=
  klEquiv PSet (Closed.actions PSet.toStrongMonad) (Closed.hasFree PSet.toStrongMonad)

noncomputable example : (labelElgot (Closed.elgotModel PSet)).toMonad ≅ PSet.toMonad :=
  monadIso (M := (Closed.elgotModel PSet).toModel.dual) eL

open scoped _root_.SSA in
example (f : (Closed.elgotModel PSet).Kl.Hom ℕ (Bool ⊕ₒ ℕ)) :
    let i := monadIso (M := (Closed.elgotModel PSet).toModel.dual) eL
    (labelElgot (Closed.elgotModel PSet)).dagger f ≫ i.hom.app Bool =
      PSet.dagger (f ≫ i.hom.app (Bool ⊕ₒ ℕ)) :=
  monadIso_dagger (M := (Closed.elgotModel PSet).toModel.dual)
    eL (Closed.elgotModel PSet).itL (fun g => realize_itL PSet _ _ g) f

end Silmaril.SSA.StrongIndexed
