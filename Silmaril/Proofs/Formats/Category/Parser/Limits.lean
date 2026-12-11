module

public import Silmaril.Formats.Category.Parser.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

@[expose] public section

namespace Silmaril.Proofs.Formats.Category.Parser
open CategoryTheory CategoryTheory.Limits

variable {σ J : Type} [SmallCategory J]

/-- The usual coherent families of outputs, spelled by a common input. -/
def relationCone (F : J ⥤ EncCat σ) : Cone F where
  pt := ⟨{a : ∀ j, (F.obj j).ast // ∀ i j (f : i ⟶ j), (F.map f).fn (a i) = a j},
    fun s a => ∀ j, (F.obj j).rel s (a.val j)⟩
  π :=
    { app j := ⟨fun a => a.val j, fun _ _ h => h j⟩
      naturality i j f := EncCat.hom_ext (funext fun a => (a.property i j f).symm) }

def relationConeIsLimit (F : J ⥤ EncCat σ) : IsLimit (relationCone F) where
  lift s := ⟨fun a => ⟨fun j => (s.π.app j).fn a, fun _ j f =>
    congrArg (fun h : s.pt ⟶ F.obj j => h.fn a) (s.w f)⟩,
    fun b a h j => (s.π.app j).preserves b a h⟩
  fac _ _ := rfl
  uniq s _ h := EncCat.hom_ext (funext fun a => Subtype.ext (funext fun j =>
    congrArg (fun k : s.pt ⟶ F.obj j => k.fn a) (h j)))

theorem relationCone_functional (F : J ⥤ FunEncCat σ) :
    (relationCone (F ⋙ FunEncCat.ι σ)).pt.rel.Functional := by
  intro _ _ _ hx hy
  exact Subtype.ext (funext fun j => (F.obj j).property (hx j) (hy j))

def functionalCone (F : J ⥤ FunEncCat σ) : Cone F where
  pt := ⟨(relationCone (F ⋙ FunEncCat.ι σ)).pt, relationCone_functional F⟩
  π :=
    { app j := ⟨(relationCone (F ⋙ FunEncCat.ι σ)).π.app j⟩
      naturality _ _ f := InducedCategory.hom_ext
        ((relationCone (F ⋙ FunEncCat.ι σ)).π.naturality f) }

noncomputable def functionalConeIsLimit (F : J ⥤ FunEncCat σ) : IsLimit (functionalCone F) :=
  isLimitOfReflects (FunEncCat.ι σ) (relationConeIsLimit (F ⋙ FunEncCat.ι σ))

theorem relationFiniteLimits (σ : Type) : HasFiniteLimits (EncCat σ) where
  out _ := ⟨fun F => ⟨⟨relationCone F, relationConeIsLimit F⟩⟩⟩

theorem functionalFiniteLimits (σ : Type) : HasFiniteLimits (FunEncCat σ) where
  out _ := ⟨fun F => ⟨⟨functionalCone F, functionalConeIsLimit F⟩⟩⟩

theorem inclusionPreservesFiniteLimits (σ : Type) : PreservesFiniteLimits (FunEncCat.ι σ) where
  preservesFiniteLimits _ := ⟨fun {F} =>
    preservesLimit_of_preserves_limit_cone (F := FunEncCat.ι σ)
      (functionalConeIsLimit F) (relationConeIsLimit (F ⋙ FunEncCat.ι σ))⟩

end Silmaril.Proofs.Formats.Category.Parser
