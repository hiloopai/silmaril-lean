module

public import Silmaril.Calculi.Forth.Premonoidal.Kleisli.Defs

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Concrete.Proofs
open Typed CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

-- The categorical monad and its tensor use definitionally equal object representations.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : Type → Type} [Monad m] [LawfulMonad m]
  {A P T : Type} {S : Spec A P T} (L : Layout T (Type)) {i o : Shape T}

theorem frame_of (s : Shape T) (f : (L.lift (J m)).Arrow i o) (x : L.obj (i ++ s)) :
    ((L.lift (J m)).frame s f).of x =
      (fun y => (L.split o s).inv (((L.split i s).hom x).1, y)) <$>
        (show m _ from f.of ((L.split i s).hom x).2) := by
  simp [Layout.frame, Layout.lift, J, Kleisli.Adjunction.toKleisli,
    Kleisli.whiskerLeft_of, typeMonadStrength, Monad.Strong.strength,
    Functor.StrongPremonoidal.tensorIso, joinM]
  rfl

variable {Z X Y U : K m}

theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ U) (x : X.of) :
    (f ≫ g).of x = (show m _ from f.of x) >>= g.of :=
  congrFun (Kleisli.Type.comp_of_eq_kleisliRight m f g) x

theorem whisker_apply (f : X ⟶ Y) (z : Z.of) (x : X.of) :
    (Z ◁ f).of (z, x) = Prod.mk z <$> (show m _ from f.of x) := rfl

theorem select_context (test : X.of → Bool) (y : Y.of)
    (f g : Z ⊗ Y ⟶ U) (z : Z.of) (x : X.of) :
    (Z ◁ select test y ≫ (DistributiveTensor.leftIso Z Y Y).inv ≫ coprod.desc f g).of (z, x) =
      if test x then f.of (z, y) else g.of (z, y) := by
  let k := (DistributiveTensor.leftIso Z Y Y).inv ≫ coprod.desc f g
  have hl : Z ◁ (coprod.inl : Y ⟶ Y ⨿ Y) ≫ k = f := by
    rw [← DistributiveTensor.inl_leftHom]
    change (coprod.inl ≫ (DistributiveTensor.leftIso Z Y Y).hom) ≫ k = f
    simp [k]
  have hr : Z ◁ (coprod.inr : Y ⟶ Y ⨿ Y) ≫ k = g := by
    rw [← DistributiveTensor.inr_leftHom]
    change (coprod.inr ≫ (DistributiveTensor.leftIso Z Y Y).hom) ≫ k = g
    simp [k]
  change (Z ◁ select test y ≫ k).of (z, x) = _
  split
  · rw [← hl]
    rw [comp_apply, comp_apply, whisker_apply, whisker_apply]
    simp [select, *]
  · rw [← hr]
    rw [comp_apply, comp_apply, whisker_apply, whisker_apply]
    simp [select, *]

theorem branch_of (ops : Operations S L m) {t : T} (h : S.flag t)
    (f g : (L.lift (J m)).Arrow i o) (a : L.obj [t]) (s : L.obj i) :
    (ops.model.algebra.branch h f g).of ((L.split [t] i).inv (s, a)) =
      if ops.test t h a then f.of ((L.split [] i).inv (s, L.empty.inv ()))
      else g.of ((L.split [] i).inv (s, L.empty.inv ())) := by
  simp only [Model.algebra, Model.route, Category.assoc, coprod.map_desc]
  rw [comp_apply]
  have hs : ((L.lift (J m)).split [t] i).hom.of ((L.split [t] i).inv (s, a)) =
      (pure (s, a) : m _) := by
    simp [Layout.lift, J, Kleisli.Adjunction.toKleisli,
      Functor.StrongPremonoidal.tensorIso, joinM]
  dsimp only
  erw [hs, pure_bind]
  simp only [Operations.model]
  erw [select_context]
  simp [Layout.lift, J, Kleisli.Adjunction.toKleisli,
    Functor.StrongPremonoidal.tensorIso, joinM]

end Silmaril.Calculi.Forth.Premonoidal.Concrete.Proofs
