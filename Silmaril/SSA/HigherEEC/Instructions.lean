module

public import Silmaril.SSA.HigherEEC.Power

/-! # Replacing primitive effect interpretations by closed procedure values -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Sig Model ElgotModel Distributive)
open _root_.SSA.EEC

universe v u

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (M : Model V) (A : V) (P Q : M.Obj)

/-- Closed procedures recover the original operation in every context. -/
def store : (A ⟶ M.hom P Q) ≃ (𝟙_ V ⟶ M.hom P (M.pow A Q)) :=
  (λ_ A).symm.homFromEquiv.trans (homPower M A P Q _)

theorem store_eq (f : A ⟶ M.hom P Q) :
    store M A P Q f = M.cur (snd (𝟙_ V) A ≫ f) := by
  change M.cur ((λ_ A).hom ≫ f) = _
  rw [leftUnitor_hom]

theorem run_store {Γ : V} (f : A ⟶ M.hom P Q) (x : Γ ⟶ A) :
    M.comp (toUnit Γ ≫ store M A P Q f) (x ≫ M.ev A Q) = x ≫ f := by
  rw [store_eq, M.comp_cur_ev, ← Category.assoc, lift_snd]

variable (S : Sig) (N : ElgotModel V)

/-- Only the effect interpretations change. Each index retains its data profile. -/
structure Stored where
  base : S.Base → V
  pop (p : S.POp) : vty N.toModel base (ofTy (S.psrc p)) ⟶ vty N.toModel base (ofTy (S.ptrg p))
  direct (e : S.EOp) : 𝟙_ V ⟶ vty N.toModel base
    (Native.Fun (ofTy (S.esrc e)) .one (.F (ofTy (S.etrg e))))
  label (e : S.EOp) : 𝟙_ V ⟶ vty N.toModel base
    (Native.Fun (ofTy (S.esrc e)) (.arr (ofTy (S.etrg e)) .ans) .ans)

/-- Bijective change of presentation, without identifying the two effects. -/
def storedEquiv : Interp S N ≃ Stored S N where
  toFun I := ⟨I.base, I.pop, fun f => store N.toModel _ _ _ (I.eopD f),
    fun f => store N.toModel _ _ _ (I.eopL f)⟩
  invFun J := ⟨J.base, J.pop, fun f => (store N.toModel _ _ _).symm (J.direct f),
    fun f => (store N.toModel _ _ _).symm (J.label f)⟩
  left_inv I := congrArg₂ (Interp.mk I.base I.pop)
    (funext fun f => (store N.toModel _ _ _).symm_apply_apply (I.eopD f))
    (funext fun f => (store N.toModel _ _ _).symm_apply_apply (I.eopL f))
  right_inv J := congrArg₂ (Stored.mk J.base J.pop)
    (funext fun f => (store N.toModel _ _ _).apply_symm_apply (J.direct f))
    (funext fun f => (store N.toModel _ _ _).apply_symm_apply (J.label f))

variable {S N} (I : Interp S N) (f : S.EOp)

theorem interp_labelOp :
    I.interpV (Native.labelOp (Γ := []) f) = (storedEquiv S N I).label f :=
  (congrArg N.cur (N.id_comp (snd _ _ ≫ I.eopL f))).trans (store_eq N.toModel _ _ _ _).symm

theorem interp_directOp :
    I.interpV (Native.directOp (Γ := []) f) = (storedEquiv S N I).direct f :=
  (congrArg N.cur (N.id_comp (snd _ _ ≫ I.eopD f))).trans (store_eq N.toModel _ _ _ _).symm

end Silmaril.SSA.HigherEEC
