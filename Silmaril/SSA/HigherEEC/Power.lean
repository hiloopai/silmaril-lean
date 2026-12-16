module

public import Silmaril.SSA.HigherEEC.Native
public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms
public import Silmaril.SSA.StrongIndexed.Closed.Hom

/-! # Exponentials into enriched hom objects, with and without cartesian closure -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open _root_.SSA (Sig Model ElgotModel Distributive)
open StrongIndexed.Closed (unc unc_comp)

universe v u

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (M : Model V) (A : V) (P Q : M.Obj)

/-- All enriched homs have exponentials by every value object. -/
def homPower (Γ : V) : (Γ ⊗ A ⟶ M.hom P Q) ≃ (Γ ⟶ M.hom P (M.pow A Q)) where
  toFun := M.cur
  invFun f := M.comp (fst Γ A ≫ f) (snd Γ A ≫ M.ev A Q)
  left_inv := M.cur_ev
  right_inv := M.cur_eta

theorem homPower_natural {Δ Γ : V} (u : Δ ⟶ Γ) (f : Γ ⊗ A ⟶ M.hom P Q) :
    homPower M A P Q Δ (u ▷ A ≫ f) = u ≫ homPower M A P Q Γ f :=
  (M.reidx_cur u f).symm

/-- In the opposite model the same representation is by a copower of the input. -/
def homCopower (Γ : V) : (Γ ⊗ A ⟶ M.hom P Q) ≃ (Γ ⟶ M.hom (M.cop A P) Q) :=
  homPower M.dual A Q P Γ

section Closed

variable [MonoidalClosed V]

/-- Compare general value functions with their specialized EEC† encoding. -/
def encode (Γ : V) : (Γ ⟶ (ihom A).obj (M.hom P Q)) ≃ (Γ ⟶ M.hom P (M.pow A Q)) :=
  (unc Γ A _).trans (homPower M A P Q Γ)

theorem encode_natural {Δ Γ : V} (u : Δ ⟶ Γ) (f : Γ ⟶ (ihom A).obj (M.hom P Q)) :
    encode M A P Q Δ (u ≫ f) = u ≫ encode M A P Q Γ f := by
  simp only [encode, Equiv.trans_apply, unc_comp, homPower_natural]

theorem decode_natural {Δ Γ : V} (u : Δ ⟶ Γ) (f : Γ ⟶ M.hom P (M.pow A Q)) :
    (encode M A P Q Δ).symm (u ≫ f) = u ≫ (encode M A P Q Γ).symm f := by
  apply (encode M A P Q Δ).injective
  rw [Equiv.apply_symm_apply, encode_natural, Equiv.apply_symm_apply]

/-- This is a comparison of value objects, including in bases without enough points. -/
def powerIso : (ihom A).obj (M.hom P Q) ≅ M.hom P (M.pow A Q) where
  hom := encode M A P Q _ (𝟙 _)
  inv := (encode M A P Q _).symm (𝟙 _)
  hom_inv_id := by rw [← decode_natural, Category.comp_id, Equiv.symm_apply_apply]
  inv_hom_id := by rw [← encode_natural, Category.comp_id, Equiv.apply_symm_apply]

theorem encode_eq {Γ : V} (f : Γ ⟶ (ihom A).obj (M.hom P Q)) :
    encode M A P Q Γ f = f ≫ (powerIso M A P Q).hom := by
  simpa only [powerIso, Category.comp_id] using encode_natural M A P Q f (𝟙 _)

end Closed

namespace Native

open _root_.SSA.EEC

variable {N : ElgotModel V} {S : Sig} (I : Interp S N)
  {Γ : Ctx S} {Δ : Stoup S} {B : VTy S.Base} {R T : CTy S.Base}

theorem interp_close (t : Cmp S (B :: Γ) (some R) T) :
    I.interpV (close t) = homPower N.toModel (I.vt B) (I.ct R) (I.ct T) (I.ctx Γ) (I.interpC t) :=
  rfl

theorem interp_call (k : Val S Γ (Fun B R T)) (v : Val S Γ B) (t : Cmp S Γ Δ R) :
    I.interpC (call k v t) =
      N.comp (I.interpC t) (N.comp (I.interpV k) (I.interpV v ≫ N.ev (I.vt B) (I.ct T))) :=
  N.assoc _ _ _

theorem interp_lam (b : Val S (B :: Γ) (.lolli R T)) :
    I.interpV (lam b) = N.cur (I.interpV b) :=
  congrArg N.cur (N.id_comp (I.interpV b))

theorem interp_app (k : Val S Γ (Fun B R T)) (v : Val S Γ B) :
    I.interpV (app k v) = N.comp (I.interpV k) (I.interpV v ≫ N.ev (I.vt B) (I.ct T)) :=
  congrArg (fun f => N.comp f (I.interpV v ≫ N.ev _ _)) (N.id_comp (I.interpV k))

end Native
end Silmaril.SSA.HigherEEC
