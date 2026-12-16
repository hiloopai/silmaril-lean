module

public import Silmaril.SSA.ModelPurity.Metalanguage.Defs

/-! Soundness for the computational metalanguage of Neel Krishnaswami's *SSA v2* §0.4. -/

public section

universe u v

namespace Silmaril.Proofs.SSA.ModelPurity.Metalanguage

open Silmaril.SSA.ModelPurity.Metalanguage
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {T : StrongMonad V} {S : Sig} (I : Interp S T)
variable {Γ Δ A B : Ty S.Base} {H : Equations S}

theorem eval_keep (u : Tm S Γ Δ) (A : Ty S.Base) :
    I.eval (u.keep A) = I.eval u ▷ I.obj A :=
  lift_fst_comp_snd (I.eval u)

theorem eval_mapLast (Γ : Ty S.Base) (v : Tm S A B) :
    I.eval (v.mapLast Γ) = I.obj Γ ◁ I.eval v :=
  lift_fst_snd_comp (I.eval v)

theorem sound (h : I.Validates H) {f g : Tm S Γ A} (d : Derives H f g) :
    I.eval f = I.eval g := by
  induction d with
  | hyp e => exact h e
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | seq _ _ ih ik => exact congrArg₂ (· ≫ ·) ih ik
  | pair _ _ ih ik => exact congrArg₂ lift ih ik
  | branches _ _ ih ik => exact congrArg₂ Distributive.case ih ik
  | bind _ _ ih ik => exact congrArg₂ T.bind ih ik
  | ret _ ih => exact congrArg T.ret ih
  | id_seq f => exact Category.id_comp (I.eval f)
  | seq_id f => exact Category.comp_id (I.eval f)
  | seq_assoc u f g => exact Category.assoc (I.eval u) (I.eval f) (I.eval g)
  | unit_eta f => exact toUnit_unique (I.eval f) _
  | pair_fst f g => exact lift_fst (I.eval f) (I.eval g)
  | pair_snd f g => exact lift_snd (I.eval f) (I.eval g)
  | pair_eta f => exact hom_ext _ (I.eval f) (lift_fst _ _) (lift_snd _ _)
  | zero_eta f => exact Distributive.abort_ext (I.eval f) _
  | inl_branches l r =>
    simp only [Interp.eval, eval_mapLast]
    exact Distributive.inl_case (I.eval l) (I.eval r)
  | inr_branches l r =>
    simp only [Interp.eval, eval_mapLast]
    exact Distributive.inr_case (I.eval l) (I.eval r)
  | sum_eta f =>
    simp only [Interp.eval, eval_mapLast]
    exact Distributive.case_eta (I.eval f)
  | seq_ret u f => exact T.comp_ret (I.eval u) (I.eval f)
  | seq_bind u f g =>
    simp only [Interp.eval, eval_keep]
    exact T.toIndexedFreyd.reidx_bind (I.eval u) (I.eval f) (I.eval g)
  | ret_bind f g => exact T.toIndexedFreyd.pure_bind (I.eval f) (I.eval g)
  | bind_ret f => exact T.toIndexedFreyd.bind_pure (I.eval f)
  | bind_assoc f g k =>
    simp only [Interp.eval, eval_keep]
    exact T.toIndexedFreyd.bind_assoc (I.eval f) (I.eval g) (I.eval k)

/-! Identify the derived do-terms using the comparison with the Freyd category. -/

theorem eval_kleisli (f : Tm S Γ (.comp A)) (g : Tm S A (.comp B)) :
    I.eval (f.kleisli g) = I.eval f ≫ T.ext (I.eval g) := by
  let u := snd (I.obj Γ) (I.obj A)
  let p : I.obj Γ ⟶ T.obj (I.obj A) := I.eval f
  let q : I.obj A ⟶ T.obj (I.obj B) := I.eval g
  exact (congrArg (T.bind p) (T.toFreyd_toIndexed_reidx u q).symm).trans
    ((T.toFreyd_toIndexed_bind _ _).symm.trans (T.toFreyd.comp_eq_bind p q).symm)

theorem eval_map (f : Tm S A B) :
    I.eval f.map = T.map (I.eval f) := by
  rw [Tm.map, eval_kleisli]
  exact (Category.id_comp _).trans (T.ext_ret (I.eval f))

theorem eval_join (A : Ty S.Base) :
    I.eval (.join A) = T.μ.app (I.obj A) := by
  rw [Tm.join, eval_kleisli]
  change 𝟙 _ ≫ T.ext (𝟙 (T.obj (I.obj A))) = _
  simp [StrongMonad.ext]

theorem eval_carry (Γ : Ty S.Base) (f : Tm S A (.comp B)) :
    I.eval (f.carry Γ) = I.obj Γ ◁ I.eval f ≫ T.str (I.obj Γ) (I.obj B) := by
  let u := snd (I.obj Γ) (I.obj A)
  let p : I.obj A ⟶ T.obj (I.obj B) := I.eval f
  let k := T.ret (fst (I.obj Γ) (I.obj A) ▷ I.obj B)
  simp only [Tm.carry, Interp.eval, eval_keep]
  exact (congrArg (fun v => T.bind v k) (T.toFreyd_toIndexed_reidx u p).symm).trans
    ((T.toFreyd_toIndexed_bind _ _).symm.trans (T.toFreyd.act_eq_bind (I.obj Γ) p).symm)

theorem eval_strength (Γ A : Ty S.Base) :
    I.eval (.strength Γ A) = T.str (I.obj Γ) (I.obj A) := by
  rw [Tm.strength, eval_carry]
  change I.obj Γ ◁ 𝟙 (T.obj (I.obj A)) ≫ T.str (I.obj Γ) (I.obj A) = _
  simp

end Silmaril.Proofs.SSA.ModelPurity.Metalanguage
