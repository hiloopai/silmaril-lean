module

public import Silmaril.SSA.StrongIndexed.Realization.Thms
public import Silmaril.SSA.Krishnaswami.Model.KleisliFragments.Thms

/-!
# Interpreting both fragments in the general Kleisli model

Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/Model/KleisliModel.lean`
and `lean/SSA/Model/KleisliFragments.lean` (§8.10). The new input is the
algebra presentation over an arbitrary base. The syntax, interpretations,
translation and transport theorems are Krishnaswami's.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed

open CategoryTheory MonoidalCategory
open _root_.SSA _root_.SSA.EEC

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {M : Model V} (L : StrongElgotMonad V) (H : Actions M L.toStrongMonad) (h : HasFree H)
variable {S : Sig} (I : EEC.Interp S (realize L H h))

noncomputable def directInterp : _root_.SSA.Interp S L.toIndexedElgotFreyd :=
  I.toD.map (kdEquiv L H h)

noncomputable def labelInterp : _root_.SSA.Interp S L.toIndexedElgotFreyd :=
  I.toL.map (klEquiv L H h)

theorem interp_direct {ε : Eff} {Γ : _root_.SSA.Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq ((kdEquiv L H h).fwd (I.interpC a.E)) ((directInterp L H h I).interp a) :=
  ((kdEquiv L H h).fwd_heq (I.ctx_toD Γ) (I.vt_toD A) (I.interpC_E a)).trans
    (I.toD.map_interp (kdEquiv L H h) (fun g => realize_itD L H h g) a).symm

theorem interp_label_lbl {Γ : _root_.SSA.Ctx S} {A B : S.LTy} (t : LTm S Γ A (.lab B)) :
    HEq ((klEquiv L H h).fwd (I.kl (ofLTy A) (ofLTy B) t.toCmp))
      ((labelInterp L H h I).interpL t) :=
  ((klEquiv L H h).fwd_heq (HEqC.tensor_eq (I.ctx_toL Γ) (I.car_toL B)) (I.car_toL A)
    (I.kform_toCmp t)).trans
    (I.toL.map_interpL (klEquiv L H h) (fun g => realize_itL L H h g) t).symm

theorem interp_label_reg {Γ : _root_.SSA.Ctx S} {A : S.LTy} (r : LTm S Γ A .reg) :
    HEq ((klEquiv L H h).fwd (I.kr (ofLTy A) r.toCmp)) ((labelInterp L H h I).interpL r) :=
  ((klEquiv L H h).fwd_heq (I.ctx_toL Γ) (I.car_toL A) (I.kform_toCmp r)).trans
    (I.toL.map_interpL (klEquiv L H h) (fun g => realize_itL L H h g) r).symm

variable (base : S.Base → V)
  (pop : ∀ p : S.POp, vty (double M) base (ofTy (S.psrc p)) ⟶
    vty (double M) base (ofTy (S.ptrg p)))
  (eop : ∀ f : S.EOp, vty (double M) base (ofTy (S.esrc f)) ⟶
    L.obj (vty (double M) base (ofTy (S.etrg f))))

/-- Supply one Kleisli interpretation of each effectful instruction for both fragments. -/
noncomputable def interp : EEC.Interp S (realize L H h) where
  base := base
  pop := pop
  eopD f := (kdEquiv L H h).inv (eop f)
  eopL f := (klEquiv L H h).inv (eop f)

theorem directInterp_eop (f : S.EOp) :
    HEq ((directInterp L H h (interp L H h base pop eop)).eop f) (eop f) := by
  let J := interp L H h base pop eop
  exact ((kdEquiv L H h).fwd_heq (J.vt_toD _).symm (J.vt_toD _).symm
    (J.toD_eop_heq f).symm).trans (heq_of_eq ((kdEquiv L H h).fwd_inv (eop f)))

theorem labelInterp_eop (f : S.EOp) :
    HEq ((labelInterp L H h (interp L H h base pop eop)).eop f) (eop f) := by
  let J := interp L H h base pop eop
  exact ((klEquiv L H h).fwd_heq (J.vt_toL _).symm (J.vt_toL _).symm
    (J.toL_eop_heq f).symm).trans (heq_of_eq ((klEquiv L H h).fwd_inv (eop f)))

end Silmaril.SSA.StrongIndexed
