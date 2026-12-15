module

public import Silmaril.SSA.CalculusInstitution.Syntax
public import Silmaril.SSA.CalculusInstitution.Interpretation
public import Silmaril.SSA.Krishnaswami.EEC.DualSem.Thms

/-! # Value and computation equations of Neel Krishnaswami's EEC† -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Enriched

open CategoryTheory Opposite _root_.SSA Silmaril.Logic.Institution

universe v u i

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {M : ElgotModel V} {S T U : Sig}

theorem profile (f : SigMap S T) (I : EEC.Interp T M) {A : S.Ty} {B : T.Ty}
    (h : substTy f.base A = B) :
    EEC.vty M.toModel (fun x => (f.base x).interp I.base) (EEC.ofTy A) = I.vt (EEC.ofTy B) := by
  rw [EEC.vty_ofTy, interp_substTy, h]
  exact (EEC.vty_ofTy _ _ _).symm

/-- Reduce the two interpretations of effectful instructions independently. -/
def restrict (f : SigMap S T) (I : EEC.Interp T M) : EEC.Interp S M where
  base x := (f.base x).interp I.base
  pop p := retype (fun X Y : V => X ⟶ Y) (profile f I (f.psrc p)) (profile f I (f.ptrg p))
    (I.pop (f.pop p))
  eopD e := retype (fun X Y : V => X ⟶ M.hom M.I (M.cop Y M.I))
    (profile f I (f.esrc e)) (profile f I (f.etrg e)) (I.eopD (f.eop e))
  eopL e := retype (fun X Y : V => X ⟶ M.hom (M.pow Y M.R) M.R)
    (profile f I (f.esrc e)) (profile f I (f.etrg e)) (I.eopL (f.eop e))

theorem restrict_pop (f : SigMap S T) (I : EEC.Interp T M) (p : S.POp) :
    HEq ((restrict f I).pop p) (I.pop (f.pop p)) := by simp only [restrict, retype_heq]

theorem restrict_D (f : SigMap S T) (I : EEC.Interp T M) (e : S.EOp) :
    HEq ((restrict f I).eopD e) (I.eopD (f.eop e)) := by simp only [restrict, retype_heq]

theorem restrict_L (f : SigMap S T) (I : EEC.Interp T M) (e : S.EOp) :
    HEq ((restrict f I).eopL e) (I.eopL (f.eop e)) := by simp only [restrict, retype_heq]

theorem restrict_id (I : EEC.Interp S M) : restrict (SigMap.identity S) I = I := rfl

theorem restrict_comp (f : SigMap S T) (g : SigMap T U) (I : EEC.Interp U M) :
    restrict (f.comp g) I = restrict f (restrict g I) :=
  EEC.Interp.ext_heq (funext fun x => (interp_substTy g.base I.base (f.base x)).symm)
    (fun p => (restrict_pop _ I p).trans ((restrict_pop f _ p).trans (restrict_pop g I _)).symm)
    (fun e => (restrict_D _ I e).trans ((restrict_D f _ e).trans (restrict_D g I _)).symm)
    (fun e => (restrict_L _ I e).trans ((restrict_L f _ e).trans (restrict_L g I _)).symm)

/-- A value category with an enriched computation category and both iterations. -/
structure Model where
  V : Type u
  [cat : Category.{v} V]
  [cart : CartesianMonoidalCategory V]
  [dist : Distributive V]
  M : ElgotModel V

attribute [instance] Model.cat Model.cart Model.dist

variable {H : Type i} (b : H → Model.{v, u})

def interpretations : Sigᵒᵖ ⥤ Type (max i u v) where
  obj S := (h : H) × EEC.Interp S.unop (b h).M
  map f := ↾fun I => ⟨I.1, restrict f.unop I.2⟩
  map_id _ := rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro I
    exact congrArg (Sigma.mk I.1) (restrict_comp g.unop f.unop I.2)

def val : Semantics values where
  models := interpretations b ⋙ typeToCat
  Den m j := m.as.2.ctx j.1 ⟶ m.as.2.vt j.2
  eval m _ a := m.as.2.interpV a

def cmp : Semantics computations where
  models := interpretations b ⋙ typeToCat
  Den m j := m.as.2.ctx j.1 ⟶ (b m.as.1).M.hom (m.as.2.stp j.2.1) (m.as.2.ct j.2.2)
  eval m _ t := m.as.2.interpC t

end Silmaril.SSA.CalculusInstitution.Enriched
