module

public import Silmaril.SSA.IndexedProducts.Shapes
public import Silmaril.SSA.IndexedProducts.Institution
public import Silmaril.SSA.CalculusInstitution.Diagram
import Silmaril.Proofs.SSA.IndexedProducts.Shapes

/-!
# Mixed and binary simple-type institutions

Signatures are categories. A diagram in a category of interpretations assigns
an object to each atom. Local equations test equality under a type algebra.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts

open CategoryTheory CalculusInstitution Silmaril.Logic.Institution

universe u v w z

namespace Shape

variable {p : Profile} {α : Type u} {β : Type v} {τ : Type w}

@[simp] theorem expand_quote (p : Profile) (t : Ty α) : (quote p t).expand = t :=
  Silmaril.Proofs.SSA.IndexedProducts.expand_quote p t

def split (p : Profile) (α : Type u) : Split (Shape p α) (Ty α) :=
  ⟨expand, quote p, expand_quote p⟩

theorem eval_expand (D : Ty.Algebra τ) (f : α → τ) (t : Shape p α) :
    Ty.fold D f t.expand = t.eval D f :=
  Silmaril.Proofs.SSA.IndexedProducts.eval_expand D f t

theorem expand_subst (f : α → Shape p β) (t : Shape p α) :
    (t.subst f).expand = t.expand.bind (fun a => (f a).expand) :=
  Silmaril.Proofs.SSA.IndexedProducts.expand_subst f t

def rename (f : α → β) (t : Shape p α) : Shape p β := t.subst (atom ∘ f)

theorem expand_rename (f : α → β) (t : Shape p α) :
    (t.rename f).expand = t.expand.map f :=
  (expand_subst _ t).trans (Ty.bind_base_map t.expand f)

/-- Distinct mixed spellings already have the same expansion at arity two. -/
theorem mixed_not_injective (α : Type u) :
    ¬ Function.Injective (expand : Shape .mixed α → Ty α) := by
  let a : Fin 2 → Shape .mixed α := fun _ => quote _ .unit
  intro h
  cases h (a₁ := .prod (.binary (by decide)) a) (a₂ := .prod (.indexed (.inr rfl)) a) rfl

end Shape

namespace TypeEquation

/-- A local equation compares two type expressions over the objects of its signature. -/
abbrev binary : Language Cat.{v,u} where
  Judgment _ := Unit
  Term {S} _ := Ty S

def presentation (p : Profile) : TermPresentation binary.{u,v} where
  Raw {S} _ := Shape p S
  split {S} _ := Shape.split p S

variable {C : Type w} [Category.{z} C] (D : Ty.Algebra C)

/-- Models are diagrams and model morphisms are natural transformations. -/
def semantics : Semantics binary.{u,v} where
  models := Diagram.diagrams C
  Den _ _ := C
  eval M _ t := t.fold D M.obj

def institution (p : Profile) := ((presentation p).semantics (semantics.{u,v} D)).institution

/-- Direct evaluation of raw trees agrees with quotient satisfaction under every link. -/
theorem sat_raw (p : Profile) {S T : Cat.{v,u}} (f : S ⟶ T) (M : T ⥤ C) (a b : Shape p S) :
    ((institution D p).obj T).Sat M
      ⟨S, f, ⟨(), (Shape.split p S).classOf a, (Shape.split p S).classOf b⟩⟩ ↔
      a.eval D (M.obj ∘ f.toFunctor.obj) = b.eval D (M.obj ∘ f.toFunctor.obj) := by
  change Ty.fold D (M.obj ∘ f.toFunctor.obj) a.expand =
    Ty.fold D (M.obj ∘ f.toFunctor.obj) b.expand ↔ _
  rw [Shape.eval_expand, Shape.eval_expand]

/-- Every profile, including indexed-only, is naturally isomorphic to the
existing binary syntax over the same diagrams. -/
def toBinary (p : Profile) : institution.{u,v} D p ≅ (semantics D).institution :=
  (presentation p).iso (semantics D)

def compare (p q : Profile) : institution.{u,v} D p ≅ institution D q :=
  toBinary D p ≪≫ (toBinary D q).symm

theorem compare_trans (p q r : Profile) :
    compare.{u,v} D p q ≪≫ compare D q r = compare D p r := by
  ext1
  simp [compare]

/-- With discrete generators the free algebra separates syntax, even if another
algebra equates, for instance, two differently associated products. -/
def freeAlgebra (α : Type u) : Ty.Algebra (Discrete (Ty (Discrete α))) where
  product a b := ⟨.product a.as b.as⟩
  unit := ⟨.unit⟩
  coprod a b := ⟨.coprod a.as b.as⟩
  empty := ⟨.empty⟩

def freeModel (α : Type u) : Discrete α ⥤ Discrete (Ty (Discrete α)) :=
  Discrete.functor fun x => ⟨.base ⟨x⟩⟩

theorem free_eval {α : Type u} (t : Ty (Discrete α)) :
    t.fold (freeAlgebra α) (freeModel α).obj = ⟨t⟩ := by
  induction t <;> simp only [Ty.fold, *] <;> rfl

theorem separates {α : Type u} (p : Profile) (a b : Shape p (Discrete α)) :
    ((institution (freeAlgebra α) p).obj (Cat.of (Discrete α))).Sat (freeModel α)
      ⟨_, 𝟙 _, ⟨(), (Shape.split _ _).classOf a, (Shape.split _ _).classOf b⟩⟩ ↔
      a.expand = b.expand := by
  change Ty.fold (freeAlgebra α) (freeModel α).obj a.expand =
    Ty.fold (freeAlgebra α) (freeModel α).obj b.expand ↔ _
  rw [free_eval, free_eval, Discrete.mk.injEq]

end TypeEquation
end Silmaril.SSA.IndexedProducts
