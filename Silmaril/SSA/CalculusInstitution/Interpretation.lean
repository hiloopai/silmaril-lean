module

public import Silmaril.SSA.CalculusInstitution.Signature
public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms

/-! # Reducts of Neel Krishnaswami's indexed Elgot Freyd interpretations -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution

open CategoryTheory _root_.SSA

universe w v u

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

theorem interp_substTy {X Y : Type} (f : X → Ty Y) (b : Y → V) (a : Ty X) :
    a.interp (fun x => (f x).interp b) = (substTy f a).interp b := by
  induction a <;> simp [substTy, Ty.interp, *]

/-- Transport an instruction to a profile with equal domain and codomain. -/
def retype {X : Type u} (H : X → X → Type w) {A B A' B' : X}
    (s : A = A') (t : B = B') (x : H A' B') : H A B :=
  cast (congrArg₂ H s t).symm x

theorem retype_heq {X : Type u} (H : X → X → Type w) {A B A' B' : X}
    (s : A = A') (t : B = B') (x : H A' B') : HEq (retype H s t x) x :=
  cast_heq _ _

theorem eq_iff_of_heq {A B : Type v} {a a' : A} {b b' : B} (h : HEq a b) (h' : HEq a' b') :
    a = a' ↔ b = b' :=
  ⟨fun e => eq_of_heq (h.symm.trans ((heq_of_eq e).trans h')),
   fun e => eq_of_heq (h.trans ((heq_of_eq e).trans h'.symm))⟩

variable {K : IndexedElgotFreyd.{w} V} {S T U : Sig}

namespace Freyd

/-- Interpret each base sort by its image and each instruction by the target
instruction, transported along equality of the interpreted profiles. -/
def restrict (f : SigMap S T) (I : Interp T K) : Interp S K where
  base x := I.ty (f.base x)
  pop p := retype (fun X Y : V => X ⟶ Y)
    ((interp_substTy f.base I.base _).trans (congrArg I.ty (f.psrc p)))
    ((interp_substTy f.base I.base _).trans (congrArg I.ty (f.ptrg p))) (I.pop (f.pop p))
  eop e := retype K.Hom
    ((interp_substTy f.base I.base _).trans (congrArg I.ty (f.esrc e)))
    ((interp_substTy f.base I.base _).trans (congrArg I.ty (f.etrg e))) (I.eop (f.eop e))

theorem restrict_ty (f : SigMap S T) (I : Interp T K) (a : S.Ty) :
    (restrict f I).ty a = I.ty (substTy f.base a) :=
  interp_substTy f.base I.base a

theorem restrict_pop (f : SigMap S T) (I : Interp T K) (p : S.POp) :
    HEq ((restrict f I).pop p) (I.pop (f.pop p)) := by
  simp only [restrict, retype_heq]

theorem restrict_eop (f : SigMap S T) (I : Interp T K) (e : S.EOp) :
    HEq ((restrict f I).eop e) (I.eop (f.eop e)) := by
  simp only [restrict, retype_heq]

theorem interp_ext {I J : Interp S K} (hb : I.base = J.base)
    (hp : ∀ p, HEq (I.pop p) (J.pop p)) (he : ∀ e, HEq (I.eop e) (J.eop e)) : I = J := by
  cases I; cases J; cases hb
  congr 1
  all_goals funext x; first | exact eq_of_heq (hp x) | exact eq_of_heq (he x)

theorem restrict_id (I : Interp S K) : restrict (SigMap.identity S) I = I := rfl

theorem restrict_comp (f : SigMap S T) (g : SigMap T U) (I : Interp U K) :
    restrict (f.comp g) I = restrict f (restrict g I) :=
  interp_ext (funext fun x => (restrict_ty g I (f.base x)).symm)
    (fun p => (restrict_pop _ I p).trans ((restrict_pop f _ p).trans (restrict_pop g I _)).symm)
    (fun e => (restrict_eop _ I e).trans ((restrict_eop f _ e).trans (restrict_eop g I _)).symm)

end Freyd

end Silmaril.SSA.CalculusInstitution
