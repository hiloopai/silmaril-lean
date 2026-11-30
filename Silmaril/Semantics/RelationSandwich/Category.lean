module

public import Silmaril.Semantics.RelationSandwich.Defs
public import Mathlib.CategoryTheory.Category.Preorder

@[expose] public section

namespace Silmaril.Semantics.RelationSandwich

open CategoryTheory

variable {A B : Type*}

/-- The preorder category has one arrow exactly when the target narrows the bounds. -/
theorem nonempty_hom_iff {S T : RelationSandwich A B} :
    Nonempty (S ⟶ T) ↔ S.lower ≤ T.lower ∧ T.upper ≤ S.upper :=
  ⟨fun ⟨f⟩ => f.le, fun h => ⟨homOfLE h⟩⟩

theorem subsingleton_hom (S T : RelationSandwich A B) : Subsingleton (S ⟶ T) :=
  inferInstance

/-- The lower-bound embedding induces a covariant functor. -/
def lowerFunctor : SetRel A B ⥤ RelationSandwich A B :=
  lowerEmbedding.monotone.functor

/-- The upper-bound embedding induces a functor from the reversed inclusion order. -/
def upperFunctor : (SetRel A B)ᵒᵈ ⥤ RelationSandwich A B :=
  upperEmbedding.monotone.functor

end Silmaril.Semantics.RelationSandwich
