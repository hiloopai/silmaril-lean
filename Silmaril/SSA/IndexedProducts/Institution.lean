module

public import Silmaril.SSA.CalculusInstitution.Thms
public import Silmaril.SSA.IndexedProducts.Split

/-!
# Natural isomorphisms for normalized presentations of typed equations

The signature maps of Krishnaswami calculus equations remain explicit.
The model comparison includes morphisms and commutes with reducts.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts

open CategoryTheory Opposite Silmaril.Logic.Institution CalculusInstitution

universe u v j t m n d d' w

variable {Sign : Type u} [Category.{v} Sign]

/-- An isomorphism over fixed signatures also gives an isomorphism in coINS. -/
def coInsIso {I J : Sign ⥤ Room.{w,m,n}} (e : I ≅ J) :
    (show CoIns from ⟨Sign, I⟩) ≅ (show CoIns from ⟨Sign, J⟩) where
  hom := ⟨𝟭 Sign, e.hom⟩
  inv := ⟨𝟭 Sign, e.inv⟩
  hom_inv_id := congrArg
    (fun η : I ⟶ I => (⟨𝟭 _, η⟩ : Inst.CoHom ⟨Sign, I⟩ ⟨Sign, I⟩)) e.hom_inv_id
  inv_hom_id := congrArg
    (fun η : J ⟶ J => (⟨𝟭 _, η⟩ : Inst.CoHom ⟨Sign, J⟩ ⟨Sign, J⟩)) e.inv_hom_id

/-- Invert a corridor given inverse translations of sentences and of the entire model category. -/
def roomIso {R T : Room.{w,m,n}} (E : R.Sen ≃ T.Sen) (β : T.Mod ≅ R.Mod)
    (h : ∀ M x, T.Sat M (E x) ↔ R.Sat (β.hom.toFunctor.obj M) x) : R ≅ T where
  hom := ⟨E, β.hom.toFunctor, h⟩
  inv := ⟨E.symm, β.inv.toFunctor, fun M x => by
    have hm : β.hom.toFunctor.obj (β.inv.toFunctor.obj M) = M :=
      congrArg (fun f : R.Mod ⟶ R.Mod => f.toFunctor.obj M) β.inv_hom_id
    simpa only [hm, E.apply_symm_apply] using (h (β.inv.toFunctor.obj M) (E.symm x)).symm⟩
  hom_inv_id := Room.hom_ext (funext E.symm_apply_apply) (congrArg Cat.Hom.toFunctor β.inv_hom_id)
  inv_hom_id := Room.hom_ext (funext E.apply_symm_apply) (congrArg Cat.Hom.toFunctor β.hom_inv_id)

variable {L K : Language.{u,j,t} Sign}
  (A : Semantics.{u,v,j,t,m,n,d} L) (B : Semantics.{u,v,j,t,m,n,d'} K)

/-- Lift local bijections without identifying sentences at different sources or links. -/
def sentenceEquiv (F : ∀ S, Equation L S ≃ Equation K S) (S : Sign) :
    Sentence L S ≃ Sentence K S where
  toFun := Sentence.translate fun X => F X
  invFun := Sentence.translate fun X => (F X).symm
  left_inv p := congrArg (Sentence.mk p.source p.link) ((F p.source).symm_apply_apply _)
  right_inv p := congrArg (Sentence.mk p.source p.link) ((F p.source).apply_symm_apply _)

/-- The full satisfaction and naturality laws follow from the native equality test.
The inverse corridor requires no separate evaluation hypothesis. -/
def equationIso (F : ∀ S, Equation L S ≃ Equation K S) (β : B.models ≅ A.models)
    (h : ∀ S M e, B.Holds M (F S e) ↔ A.Holds ((β.hom.app (op S)).toFunctor.obj M) e) :
    A.institution ≅ B.institution :=
  NatIso.ofComponents
    (fun S => roomIso (sentenceEquiv F S) (β.app (op S))
      (A.sat_translate B (fun X => F X) β.hom h))
    (fun f => Room.hom_ext rfl (A.natural B β.hom f).symm)

/-- Raw terms checked at a normalized judgment, with a split expansion at each such judgment. -/
structure TermPresentation (L : Language.{u,j,t} Sign) where
  Raw : {S : Sign} → L.Judgment S → Type t
  split : ∀ {S : Sign} (a : L.Judgment S), Split (Raw a) (L.Term a)

namespace TermPresentation

variable (P : TermPresentation L) (A : Semantics.{u,v,j,t,m,n,d} L)

/-- Terms are equivalence classes modulo identical expansion. -/
def language : Language Sign where
  Judgment := L.Judgment
  Term a := (P.split a).Classes

def semantics : Semantics P.language where
  models := A.models
  Den := A.Den
  eval {_} M {a} x := A.eval M ((P.split a).equiv x)

def equations (S : Sign) : Equation P.language S ≃ Equation L S where
  toFun e := ⟨e.judgment, (P.split _).equiv e.lhs, (P.split _).equiv e.rhs⟩
  invFun e := ⟨e.judgment, (P.split _).equiv.symm e.lhs, (P.split _).equiv.symm e.rhs⟩
  left_inv e := congrArg₂ (Equation.mk e.judgment)
    ((P.split _).equiv.symm_apply_apply e.lhs) ((P.split _).equiv.symm_apply_apply e.rhs)
  right_inv e := congrArg₂ (Equation.mk e.judgment)
    ((P.split _).equiv.apply_symm_apply e.lhs) ((P.split _).equiv.apply_symm_apply e.rhs)

/-- Expansion and quotation are naturally inverse on classes, with all native models retained. -/
def iso : (P.semantics A).institution ≅ A.institution :=
  equationIso (P.semantics A) A P.equations (Iso.refl A.models) (fun _ _ _ => Iff.rfl)

def coInsIso : (show CoIns from (P.semantics A).inst) ≅ (show CoIns from A.inst) :=
  IndexedProducts.coInsIso (P.iso A)

end TermPresentation
end Silmaril.SSA.IndexedProducts
