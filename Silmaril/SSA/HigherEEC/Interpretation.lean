module

public import Silmaril.SSA.HigherEEC.Semantics
public import Silmaril.SSA.Krishnaswami.EEC.Purity.Thms

/-! # Exact agreement on native judgments and exponential comparisons -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Sig Model ElgotModel Distributive)
open _root_.SSA.EEC (Interp Ctx Stoup Val Cmp VTy CTy)
open StrongIndexed.Closed (unc unc_comp)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  [MonoidalClosed V] {S : Sig} {N : ElgotModel V} (I : Interp S N)
  {K : Constants S} (e : Environment I K)

section Native

variable {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base}

theorem eval_value (a : Val S Γ A) : HEq (eval I e (.value a)) (I.interpV a) :=
  cast_heq _ _

theorem eval_compute (t : Cmp S Γ Δ P) : HEq (eval I e (.compute t)) (I.interpC t) :=
  cast_heq _ _

theorem value_iff (a b : Val S Γ A) :
    eval I e (.value a) = eval I e (.value b) ↔ I.interpV a = I.interpV b :=
  (Equiv.cast _).injective.eq_iff

theorem compute_iff (t u : Cmp S Γ Δ P) :
    eval I e (.compute t) = eval I e (.compute u) ↔ I.interpC t = I.interpC u :=
  (Equiv.cast _).injective.eq_iff

end Native

variable {X Y A B : Value S.Base} {P Q : Computation S.Base}

theorem eval_extend (s : Term K X Y) (a : Value S.Base) :
    eval I e (s.extend a) = eval I e s ▷ vt I a := by
  change lift (fst _ _ ≫ _) (snd _ _) = _
  ext <;> simp

theorem eval_lam_comp (s : Term K X Y) (t : Term K (.prod Y A) B) :
    eval I e (s.comp t.lam) = eval I e ((s.extend A).comp t).lam := by
  apply (unc (vt I X) (vt I A) (vt I B)).injective
  simp only [eval, unc_comp, Equiv.apply_symm_apply, eval_extend]

/-- The typed conversion really is the closed-base object isomorphism. -/
theorem eval_toPower (f : Term K X (.fn A (.hom P Q))) :
    eval I e f.toPower = eval I e f ≫ (powerIso N.toModel (vt I A) (ct I P) (ct I Q)).hom :=
  encode_eq N.toModel _ _ _ _

theorem eval_fromPower (f : Term K X (.hom P (.pow A Q))) :
    eval I e f.fromPower = eval I e f ≫ (powerIso N.toModel (vt I A) (ct I P) (ct I Q)).inv := by
  have h := decode_natural N.toModel (vt I A) (ct I P) (ct I Q) (eval I e f) (𝟙 _)
  rw [Category.comp_id] at h
  exact h

theorem mapRet_pure (p q : Ports S.Base) (w : Term K (.prod X p.payload) q.payload) :
    Model.toK (p.ret I) (q.ret I) (eval I e (.mapRet p q w)) = N.Kd.pure (eval I e w) :=
  Model.toK_ofK _ _ _

theorem mapLab_pure (p q : Ports S.Base) (w : Term K (.prod X p.payload) q.payload) :
    Model.toK (M := N.toModel.dual) (p.lab I) (q.lab I) (eval I e (.mapLab p q w)) =
      N.Kl.pure (eval I e w) :=
  Model.toK_ofK (M := N.toModel.dual) _ _ _

end Silmaril.SSA.HigherEEC
