module

public import Silmaril.SSA.CalculusInstitution.Inline
public import Silmaril.SSA.CalculusInstitution.Freyd
public import Silmaril.SSA.Krishnaswami.Cat.HEqCongr.Thms

public section

namespace Silmaril.Proofs.SSA.CalculusInstitution.Inline

open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA
open Silmaril.SSA.CalculusInstitution

universe w v u

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {K : IndexedElgotFreyd.{w} V} {S T : Sig} (f : SigMap S T) (I : Interp T K)

theorem ctx (Γ : Ctx S) : (Freyd.restrict f I).ctx Γ = I.ctx (f.ctx Γ) := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => exact HEqC.tensor_eq ih (Freyd.restrict_ty f I a)

theorem var {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) :
    HEq ((Freyd.restrict f I).var x) (I.var (f.var x)) := by
  induction x with
  | z => exact HEqC.snd (ctx f I _) (Freyd.restrict_ty f I _)
  | @s Γ A B x ih =>
    exact HEqC.comp (ctx f I (B :: Γ)) (ctx f I Γ) (Freyd.restrict_ty f I A)
      (HEqC.fst (ctx f I Γ) (Freyd.restrict_ty f I B)) ih

theorem popAt {Γ : Ctx T} {A B : T.Ty} {ε : Eff} (p : T.POp) (s : A = T.psrc p)
    (t : B = T.ptrg p) (a : Tm T ε Γ A) :
    I.interp (SigMap.popAt p s t a) = K.bind (I.interp a) (K.pure (snd _ _ ≫
      retype (fun X Y : V => X ⟶ Y) (congrArg I.ty s) (congrArg I.ty t) (I.pop p))) := by
  subst A B; rfl

theorem eopAt {Γ : Ctx T} {A B : T.Ty} (e : T.EOp) (s : A = T.esrc e)
    (t : B = T.etrg e) (a : Tm T .imp Γ A) :
    I.interp (SigMap.eopAt e s t a) = K.bind (I.interp a) (K.reidx (snd _ _)
      (retype K.Hom (congrArg I.ty s) (congrArg I.ty t) (I.eop e))) := by
  subst A B; rfl

theorem pureAt {Γ : Ctx T} {A B : T.Ty} (p : T.POp) (s : A = T.psrc p)
    (t : B = T.ptrg p) (a : Tm T .pure Γ A) :
    I.interpP (SigMap.popAt p s t a) = I.interpP a ≫
      retype (fun X Y : V => X ⟶ Y) (congrArg I.ty s) (congrArg I.ty t) (I.pop p) := by
  subst A B; simp only [SigMap.popAt, Interp.interpP]; rfl

theorem pop {p : S.POp} :
    HEq ((Freyd.restrict f I).pop p)
      (retype (fun X Y : V => X ⟶ Y) (congrArg I.ty (f.psrc p)) (congrArg I.ty (f.ptrg p))
        (I.pop (f.pop p))) :=
  (Freyd.restrict_pop f I p).trans (cast_heq _ _).symm

theorem eop {e : S.EOp} :
    HEq ((Freyd.restrict f I).eop e)
      (retype K.Hom (congrArg I.ty (f.esrc e)) (congrArg I.ty (f.etrg e)) (I.eop (f.eop e))) :=
  (Freyd.restrict_eop f I e).trans (cast_heq _ _).symm

/-- Congruence for the categorical operations, following Krishnaswami's
heterogeneous induction in `lean/SSA/Model/Transport.lean`. -/
local macro "inline_step" : tactic => `(tactic| first
  | assumption
  | exact ctx _ _ _
  | exact Freyd.restrict_ty _ _ _
  | exact var _ _ _
  | exact pop _ _
  | exact eop _ _
  | apply HEqC.tensor_eq
  | apply HEqC.sum_eq
  | apply IndexedFreyd.pure_heq
  | apply IndexedFreyd.reidx_heq
  | apply IndexedFreyd.bind_heq
  | apply IndexedFreyd.case_heq
  | apply IndexedFreyd.abort_heq
  | apply IndexedElgotFreyd.iter_heq
  | apply HEqC.comp
  | apply HEqC.lift
  | apply HEqC.id
  | apply HEqC.toUnit
  | apply HEqC.fst
  | apply HEqC.snd
  | apply HEqC.inl
  | apply HEqC.inr
  | apply HEqC.case
  | apply HEqC.abort
  | rfl)

theorem interp {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq ((Freyd.restrict f I).interp a) (I.interp (f.tm a)) := by
  induction a <;> simp only [SigMap.tm, Interp.interp, popAt, eopAt] <;> repeat' inline_step

theorem interpP {Γ : Ctx S} {A : S.Ty} (a : Tm S .pure Γ A) :
    HEq ((Freyd.restrict f I).interpP a) (I.interpP (f.tm a)) := by
  induction Γ, A, a using Interp.interpP.induct <;>
    simp only [SigMap.tm, Interp.interpP, pureAt] <;> repeat' inline_step

theorem lty (L : S.LTy) : (Freyd.restrict f I).lty L = I.lty (f.lty L) :=
  (Freyd.restrict_ty f I L.erase).trans (congrArg I.ty (f.erase L).symm)

theorem opAt {Γ : Ctx T} {L : T.LTy} {A B : T.Ty} (e : T.EOp) (s : A = T.esrc e)
    (t : B = T.etrg e) (a : Tm T .pure Γ A) (b : Reg T (B :: Γ) L) :
    I.interpL (SigMap.opAt e s t a b) = K.bind (K.reidx (I.interpP a)
      (retype K.Hom (congrArg I.ty s) (congrArg I.ty t) (I.eop e))) (I.interpL b) := by
  subst A B; rfl

theorem interpL {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (t : LTm S Γ L P) :
    HEq ((Freyd.restrict f I).interpL t) (I.interpL (f.ltm t)) := by
  induction t
  case' slet Γ L M P t u ht hu => cases P
  all_goals simp only [SigMap.ltm, Interp.interpL, opAt, Interp.sbind]
  all_goals repeat' first
    | assumption
    | exact lty _ _ _
    | exact interpP _ _ _
    | apply HEqC.whiskerRight
    | apply HEqC.whiskerLeft
    | inline_step

end Silmaril.Proofs.SSA.CalculusInstitution.Inline
