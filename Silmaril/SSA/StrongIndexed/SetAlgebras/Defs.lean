module

public import Silmaril.SSA.Krishnaswami.Model.Alg.Thms
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Eilenberg–Moore algebras on Set

The category uses Neel Krishnaswami's algebras and homomorphisms from
*ssa-v2*, `lean/SSA/Model/Alg.lean`. New constructions connect these to
Mathlib and present the colimit of an arbitrary small diagram.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed.SetAlgebras

open CategoryTheory Limits
open _root_.SSA (Alg)
open _root_.SSA.TypeMonad

universe u
variable (T : CategoryTheory.Monad (Type u))

scoped instance algCategory : Category.{u} (Alg T) where
  Hom := Alg.Hom
  id := Alg.Hom.id
  comp := Alg.Hom.comp
  id_comp := Alg.Hom.id_comp
  comp_id := Alg.Hom.comp_id
  assoc := Alg.Hom.comp_assoc

/-- Bundle the functions as arrows in Mathlib's type category. -/
def toEM : Alg T ⥤ T.Algebra where
  obj P := {
    A := P.carrier
    a := ↾P.act
    unit := by ext x; exact P.act_eta x
    assoc := by ext x; exact P.act_mu x }
  map f := { f := ↾f.toFun, h := by ext x; exact (f.map_act x).symm }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Take the underlying functions. -/
def fromEM : T.Algebra ⥤ Alg T where
  obj P := {
    carrier := P.A
    act := P.a
    act_eta x := congrArg (fun f : P.A ⟶ P.A => f x) P.unit
    act_mu x := congrArg (fun f : T.obj (T.obj P.A) ⟶ P.A => f x) P.assoc }
  map {P Q} f := { toFun := f.f, map_act x := congrArg (fun k : T.obj P.A ⟶ Q.A => k x) f.h.symm }
  map_id _ := rfl
  map_comp _ _ := rfl

def equivalence : Alg T ≌ T.Algebra where
  functor := toEM T
  inverse := fromEM T
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := rfl

/-- The free algebra of the pinned development, functorial on maps. -/
def free : Type u ⥤ Alg T := T.free ⋙ fromEM T

theorem free_obj (X : Type u) : (free T).obj X = Alg.free T X := rfl

variable {T} {J : Type u} [SmallCategory J] (D : J ⥤ Alg T)

/-- One generator for each element of each object of the diagram. -/
abbrev Gen := Σ j, (D.obj j).carrier

/-- Equations impose the algebra operations and identify along every arrow. -/
inductive Rel : T.obj (Gen D) → T.obj (Gen D) → Prop
  | act (j : J) (t : T.obj (D.obj j).carrier) :
      Rel (eta T _ ⟨j, (D.obj j).act t⟩) (fmap T (Sigma.mk j) t)
  | map {j k : J} (f : j ⟶ k) (a : (D.obj j).carrier) :
      Rel (eta T _ ⟨k, (D.map f).toFun a⟩) (eta T _ ⟨j, a⟩)

/-- The quotient algebra presented by the generators and relations. -/
noncomputable abbrev presented := Alg.pres T (Gen D) (Rel D)

noncomputable def gen (j : J) (a : (D.obj j).carrier) : (presented D).carrier :=
  Alg.Pres.mk T _ (Rel D) (eta T _ ⟨j, a⟩)

/-- The map of generators prescribed by any cocone. -/
def values (s : Cocone D) (x : Gen D) : s.pt.carrier := (s.ι.app x.1).toFun x.2

end Silmaril.SSA.StrongIndexed.SetAlgebras
