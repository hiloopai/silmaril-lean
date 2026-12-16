module

import Silmaril.SSA.ModelPurity.Metalanguage.Thms
import Silmaril.SSA.Krishnaswami.Model.RelMonad.Part1.Thms

/-! Derivations in the computational metalanguage and tests in
Neel Krishnaswami's powerset model from *SSA v2*. -/

namespace Silmaril.SSA.ModelPurity.Metalanguage

open CategoryTheory
open _root_.SSA

variable {S : Sig} {Γ A B C D : Ty S.Base}
variable {V : Type*} [Category V] [CartesianMonoidalCategory V] [Distributive V]
variable {T : StrongMonad V} (I : Interp S T)

/-- Run a computation producing a sum, then case, then continue.
The first computation stays outside the two branches. -/
example (p : Tm S Γ (.comp (.sum A B))) (l : Tm S (.prod Γ A) (.comp C))
    (r : Tm S (.prod Γ B) (.comp C)) (k : Tm S (.prod Γ C) (.comp D)) :
    I.eval (.bind (.bind p (.branches l r)) k) =
      I.eval (.bind p (.branches (.bind l (.seq (.keep .fst C) k))
        (.bind r (.seq (.keep .fst C) k)))) :=
  I.sound ((Derives.bind_assoc p _ k).trans (.bind (.refl p) (Derives.branches_bind_wk l r k)))

/-- An equation on primitives can be used under a branch and a binder. -/
example {H : Equations S} (h : I.Validates H) (f g : S.Op (.prod Γ A) (.comp C))
    (e : H (.op f) (.op g)) (p : Tm S Γ (.comp (.sum A B))) (r : Tm S (.prod Γ B) (.comp C)) :
    I.eval (.bind p (.branches (.op f) r)) = I.eval (.bind p (.branches (.op g) r)) :=
  I.sound_of_validates h (.bind (.refl p) (.branches (.hyp e) (.refl r)))

/-- The two layers of a computation can be flattened after returning the inner one. -/
example (A : Ty S.Base) : I.eval (.seq (.ret .id) (.join A)) = 𝟙 (I.obj (.comp A)) := by
  simp only [Interp.eval, Interp.eval_join]
  exact (congrArg (· ≫ T.μ.app (I.obj A)) (T.unit_eq_ret _).symm).trans (T.left_unit _)

private def emptySig : Sig where
  Base := Empty
  Op _ _ := Empty

private def powerset : Interp emptySig TypeModel.powersetStrong.{0} where
  base := Empty.elim
  op := Empty.elim

/-- The two constructors of a binary sum remain distinct even under return. -/
example : ¬ Eqv (S := emptySig) (.ret (.inl (A := .unit) (B := .unit))) (.ret .inr) := by
  intro h
  have e := congrArg (fun k : PUnit ⟶ Set (PUnit ⊕ PUnit) => k PUnit.unit) (powerset.sound h)
  exact Sum.inl_ne_inr (Set.singleton_injective e)

private theorem not_constant : ¬ Eqv (S := emptySig) (.id (Γ := .comp .unit)) (.ret .unit) := by
  intro h
  have e := congrArg (fun k : Set PUnit ⟶ Set PUnit => k ∅) (powerset.sound h)
  exact Set.singleton_ne_empty PUnit.unit e.symm

/-- Discarding the result of a computation need not erase its effect. -/
example : ¬ Eqv (S := emptySig) (.bind (.id (Γ := .comp .unit)) (.ret .unit)) (.ret .unit) :=
  fun h => not_constant ((Derives.bind_ret _).symm.trans
    ((Derives.bind (.refl _) (.ret (.unit_eta .snd))).trans h))

end Silmaril.SSA.ModelPurity.Metalanguage
