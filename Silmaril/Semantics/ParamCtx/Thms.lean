module

public import Silmaril.Semantics.ParamCtx.Defs
public import Mathlib.CategoryTheory.Category.Basic

/-! # Host parameter contexts — theorems

Mathlib `Category` instances for the structures of `ParamCtx.Defs`:

* The **Kleisli category** of a `SubstSystem`: objects are contexts, morphisms
  are simultaneous substitutions, composition is `compSubst`.
* The **indexed-family category**: objects are `IndexedFamily`, morphisms are
  `Hom` (base map + fibrewise transport).
* The **category of elements** of a `FamilyAction`: objects are
  (context, statement) pairs, morphisms are substitution-compatible maps.

The Kleisli category is the central construction: a family action is a functor
from it, and an environment presheaf is a contravariant functor on its
renaming subcategory.
-/

@[expose] public section

namespace Silmaril.Semantics.ParamCtx

open CategoryTheory

universe u v w

-- ============================================================================
-- § 1  Kleisli category of a substitution system
-- ============================================================================

/-- Wrapper type for the objects of the Kleisli category.  Each substitution
system gets its own type, so distinct systems on the same context type do not
share the `Category` instance. -/
structure SubstSystem.Kleisli (S : SubstSystem.{u, v, w}) where
  /-- The underlying context. -/
  obj : S.Ctx

instance (S : SubstSystem.{u, v, w}) : Category.{max v w} S.Kleisli where
  Hom a b := S.Subst a.obj b.obj
  id a := S.idSubst a.obj
  comp {_a _b _c} f g := S.compSubst g f
  id_comp f := S.idSubst_compSubst f
  comp_id f := S.compSubst_idSubst f
  assoc f g h := (S.compSubst_assoc h g f).symm

/-- In the Kleisli category, `𝟙` is the identity substitution (variable
embedding). -/
@[simp] theorem SubstSystem.Kleisli.id_eq (S : SubstSystem.{u, v, w})
    (a : S.Kleisli) :
    (𝟙 a : S.Subst a.obj a.obj) = S.idSubst a.obj := rfl

/-- In the Kleisli category, `f ≫ g = compSubst g f`. -/
@[simp] theorem SubstSystem.Kleisli.comp_eq (S : SubstSystem.{u, v, w})
    {a b c : S.Kleisli} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g : S.Subst a.obj c.obj) = S.compSubst g f := rfl

-- ============================================================================
-- § 1½  Renaming category of a renaming system
-- ============================================================================

/-- Wrapper type for the objects of the renaming category.  Each renaming
system gets its own type, so distinct systems on the same context type do not
share the `Category` instance. -/
structure RenamingSystem.RenCat (R : RenamingSystem.{u, v, w}) where
  /-- The underlying context. -/
  obj : R.Ctx

instance (R : RenamingSystem.{u, v, w}) : Category.{v} R.RenCat where
  Hom a b := R.Ren a.obj b.obj
  id _a := id
  comp {_a _b _c} f g := g ∘ f
  id_comp _f := rfl
  comp_id _f := rfl
  assoc _f _g _h := rfl

/-- In the renaming category, `𝟙` is the identity function. -/
@[simp] theorem RenamingSystem.RenCat.id_eq (R : RenamingSystem.{u, v, w})
    (a : R.RenCat) :
    (𝟙 a : R.Ren a.obj a.obj) = id := rfl

/-- In the renaming category, `f ≫ g = g ∘ f`. -/
@[simp] theorem RenamingSystem.RenCat.comp_eq (R : RenamingSystem.{u, v, w})
    {a b c : R.RenCat} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g : R.Ren a.obj c.obj) = g ∘ f := rfl

/-- The renaming category of a substitution system is the same as the
renaming category of its derived renaming system. -/
example (S : SubstSystem.{u, v, w}) :
    Category S.toRenamingSystem.RenCat := inferInstance

-- ============================================================================
-- § 2  Indexed-family category
-- ============================================================================

instance : Category.{max u v} IndexedFamily.{u, v} where
  Hom := IndexedFamily.Hom
  id A := IndexedFamily.Hom.id A
  comp {_A _B _C} f g := IndexedFamily.Hom.comp g f
  id_comp f := IndexedFamily.Hom.id_comp f
  comp_id f := IndexedFamily.Hom.comp_id f
  assoc f g h := IndexedFamily.Hom.comp_assoc h g f

/-- In the indexed-family category, `𝟙` is the identity morphism. -/
@[simp] theorem IndexedFamily.id_eq (A : IndexedFamily.{u, v}) :
    (𝟙 A : IndexedFamily.Hom A A) = Hom.id A := rfl

/-- In the indexed-family category, `f ≫ g = Hom.comp g f`. -/
@[simp] theorem IndexedFamily.comp_eq {A B C : IndexedFamily.{u, v}}
    (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g : IndexedFamily.Hom A C) = Hom.comp g f := rfl

-- ============================================================================
-- § 3  Category of elements
-- ============================================================================

theorem elemHom_ext {S : SubstSystem.{u, v, w}} {A : FamilyAction S}
    {a b : A.Elements} {f g : FamilyAction.Elements.Hom A a b}
    (h : f.subst = g.subst) : f = g := by
  rcases f with ⟨_, _⟩; rcases g with ⟨_, _⟩; cases h; rfl

instance {S : SubstSystem.{u, v, w}} (A : FamilyAction S) :
    Category.{max v w} A.Elements where
  Hom a b := FamilyAction.Elements.Hom A a b
  id a := FamilyAction.Elements.Hom.idHom A a
  comp {_a _b _c} f g := FamilyAction.Elements.Hom.comp A g f
  id_comp f := elemHom_ext (S.idSubst_compSubst f.subst)
  comp_id f := elemHom_ext (S.compSubst_idSubst f.subst)
  assoc f g h := elemHom_ext (S.compSubst_assoc h.subst g.subst f.subst).symm

-- ============================================================================
-- § 4  Renaming subcategory
-- ============================================================================

/-- A renaming embeds into the Kleisli category as a substitution that sends
each variable to its renamed variable expression. -/
def SubstSystem.Kleisli.ofRen {S : SubstSystem.{u, v, w}} {a b : S.Kleisli}
    (ρ : S.Ren a.obj b.obj) : a ⟶ b :=
  S.renToSubst ρ

/-- The renaming embedding preserves identity. -/
@[simp] theorem SubstSystem.Kleisli.ofRen_id (S : SubstSystem.{u, v, w})
    (a : S.Kleisli) :
    SubstSystem.Kleisli.ofRen (S := S) (a := a) (b := a) id = 𝟙 a := rfl

/-- The renaming embedding preserves composition. -/
theorem SubstSystem.Kleisli.ofRen_comp (S : SubstSystem.{u, v, w})
    {a b c : S.Kleisli} (ρ : S.Ren a.obj b.obj) (ρ' : S.Ren b.obj c.obj) :
    (SubstSystem.Kleisli.ofRen ρ ≫ SubstSystem.Kleisli.ofRen ρ' : a ⟶ c) =
      SubstSystem.Kleisli.ofRen (ρ' ∘ ρ) := by
  show S.compSubst (S.renToSubst ρ') (S.renToSubst ρ) = S.renToSubst (ρ' ∘ ρ)
  funext x
  exact S.bind_at_var _ (ρ x)

-- ============================================================================
-- § 5  Concrete instance verification
-- ============================================================================

/-- The simple substitution system gives a valid Mathlib category. -/
example : Category simpleSubstSystem.Kleisli := inferInstance

/-- The indexed-family category is a valid Mathlib category. -/
example : Category IndexedFamily := inferInstance

/-- The category of elements of the simple family action is a valid Mathlib
category. -/
example : Category.{0} simpleFamilyAction.Elements := inferInstance

end Silmaril.Semantics.ParamCtx
