module

public import Silmaril.Logic.Institution.Morphism
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic

@[expose] public section

/-! # Axiom families over a common institution -/

namespace Silmaril.Logic.Institution

open CategoryTheory

universe u v w m n

variable {Sign : Type u} [Category.{v} Sign] (I : Sign ⥤ Room.{w, m, n})

/-- A set of axioms at each signature, stable under sentence translation.
The order is pointwise inclusion, before semantic closure. -/
abbrev AxiomFamily := Subfunctor (sentenceFunctor I)

namespace AxiomFamily

/-- Present the same signatures with additional axioms. Stability is precisely the
condition for each signature map to lift to a presentation map. -/
def presentation (A : AxiomFamily I) : Sign ⥤ Presentation I where
  obj S := ⟨S, A.obj S⟩
  map σ := ⟨σ, A.map σ⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An inclusion of axiom sets acts by identity signature maps. -/
def inclusion {A B : AxiomFamily I} (h : A ≤ B) :
    presentation I A ⟶ presentation I B where
  app S := ⟨𝟙 S, Spec.mapsTo_map_id (h S)⟩
  naturality _ _ σ := Presentation.hom_ext ((Category.comp_id σ).trans (Category.id_comp σ).symm)

/-- Restrict each room to the models of the theory presented by the additional axioms. -/
def institution (A : AxiomFamily I) : Sign ⥤ Room.{w, m, n} :=
  presentation I A ⋙ Theory.ofPresentation I ⋙ Theory.institution I

/-- Bundle the restricted room functor with its signature category. -/
abbrev extension (A : AxiomFamily I) : CoIns.{u, v, w, m, n} :=
  { Sign := Sign, I := institution I A }

/-- Sentences go forward and models of the stronger theory restrict to the weaker one. -/
def comorphism {A B : AxiomFamily I} (h : A ≤ B) : extension I A ⟶ extension I B :=
  ⟨𝟭 Sign, Functor.whiskerRight (inclusion I h) (Theory.ofPresentation I ⋙ Theory.institution I)⟩

theorem inclusion_comp {A B C : AxiomFamily I} (h : A ≤ B) (k : B ≤ C) (S : Sign) :
    (inclusion I (h.trans k)).app S = (inclusion I h).app S ≫ (inclusion I k).app S :=
  Presentation.hom_ext (Category.id_comp (𝟙 S)).symm

/-- Axiom inclusion at a fixed signature acts by a corridor. -/
def atSignature (S : Sign) : AxiomFamily I ⥤ Room.{w, m, n} where
  obj A := (institution I A).obj S
  map f := (comorphism I f.le).ρ.app S
  map_id A := (Theory.ofPresentation I ⋙ Theory.institution I).map_id ((presentation I A).obj S)
  map_comp f g := by
    let F := Theory.ofPresentation I ⋙ Theory.institution I
    exact (congrArg F.map (inclusion_comp I f.le g.le S)).trans (F.map_comp _ _)

/-- The category of institutions here uses comorphisms. -/
def family : AxiomFamily I ⥤ CoIns.{u, v, w, m, n} where
  obj := extension I
  map f := comorphism I f.le
  map_id A := Inst.CoHom.ext (by rfl)
    (NatTrans.ext (funext fun S => (atSignature I S).map_id A))
  map_comp f g := Inst.CoHom.ext (by rfl)
    (NatTrans.ext (funext fun S => (atSignature I S).map_comp f g))

/-- Remember the specified comorphism from the extension by no axioms. -/
def relativeFamily : AxiomFamily I ⥤ Under ((family I).obj ⊥) :=
  { obj A := Under.mk ((family I).map (homOfLE (bot_le : ⊥ ≤ A)))
    map f := Under.homMk ((family I).map f) ((family I).map_comp (homOfLE bot_le) f).symm }

/-- Package any base model satisfying the axioms. Closure adds no model obligations. -/
def model (A : AxiomFamily I) (S : Sign) (M : (I.obj S).Mod)
    (h : M ∈ (I.obj S).modelsOf (A.obj S)) : ((institution I A).obj S).Mod :=
  ⟨M, fun _ hφ => hφ M h⟩

end AxiomFamily
end Silmaril.Logic.Institution
