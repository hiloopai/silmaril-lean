module

public import Silmaril.Logic.Isabelle.Derivation.Institution.Thms

@[expose] public section

/-! # Translations compatible with the concrete Isabelle institutions -/

namespace Silmaril.Logic.Isabelle.Derivation

open CategoryTheory Institution Isabelle.Pure Consequence
open Institution.Metatheory (HolSig LogicalSystem)

universe u

/-- The presentation of an Isabelle object logic. The universe selects the models. -/
structure Presented : Type u where
  axioms : Axioms

namespace Presented

variable {A B C : Presented.{u}}

/-- A proof translation together with an institution comorphism. They must agree
on the syntax and premise sets of institutional judgments. There is no prescribed
action on bound variables or local assumptions of non-global judgments. -/
structure Hom (A B : Presented.{u}) where
  syn : WTranslation (proofs A.axioms) (proofs B.axioms)
  sem : AxiomFamily.extension Pure.inst.{u} A.axioms ⟶ AxiomFamily.extension Pure.inst.{u} B.axioms
  context_eq : ∀ S P, syn.ax (.global S P) = .global (sem.Φ.obj S) ((sem.ρ.app S).sen '' P)
  formula_eq : ∀ S (φ : Sentence S), syn.c φ.val = ((sem.ρ.app S).sen φ).val

def Hom.id (A : Presented.{u}) : Hom A A where
  syn := WTranslation.id _
  sem := 𝟙 _
  context_eq S P := congrArg (Context.global S) (Set.image_id P).symm
  formula_eq _ _ := rfl

def Hom.comp (f : Hom A B) (g : Hom B C) : Hom A C where
  syn := f.syn.comp g.syn
  sem := f.sem ≫ g.sem
  context_eq S P := by
    change g.syn.ax (f.syn.ax (.global S P)) = _
    rw [f.context_eq, g.context_eq]
    exact congrArg (Context.global _) (Set.image_comp _ _ P).symm
  formula_eq S φ := (congrArg g.syn.c (f.formula_eq S φ)).trans (g.formula_eq _ _)

theorem Hom.ext {f g : Hom A B} (h : f.syn = g.syn) (k : f.sem = g.sem) : f = g := by
  cases f; cases g; cases h; cases k; rfl

instance : Category Presented.{u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext rfl (Category.id_comp f.sem)
  comp_id f := Hom.ext rfl (Category.comp_id f.sem)
  assoc f g h := Hom.ext rfl (Category.assoc f.sem g.sem h.sem)

/-- Retain the action on every proof tree, including proofs under binders. -/
def toProofs : Presented.{u} ⥤ WSys where
  obj A := system A.axioms
  map f := f.syn
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Retain the signature and sentence translations and contravariant model functors. -/
def toInstitutions : Presented.{u} ⥤ CoIns.{0, 0, 0, u + 1, u + 1} where
  obj A := family.obj A.axioms
  map f := f.sem
  map_id _ := rfl
  map_comp _ _ := rfl

end Presented
end Silmaril.Logic.Isabelle.Derivation
