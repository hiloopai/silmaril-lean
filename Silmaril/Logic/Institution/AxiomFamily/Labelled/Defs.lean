module

public import Silmaril.Logic.Institution.AxiomFamily.Thms
public import Mathlib.CategoryTheory.Products.Basic

@[expose] public section

/-! # Institutions with a global axiom family chosen by each model

The family is held fixed by reduct and by model morphisms. A model
at S is only required to interpret the axioms at S. -/

namespace Silmaril.Logic.Institution.AxiomFamily.Labelled

open CategoryTheory

universe m n

variable {Sign : Type} [Category.{0} Sign] (I : Sign ⥤ Room.{0, m, n})

/-- The interpretation satisfies the local instances of its global label. -/
def compatible (S : Sign) : ObjectProperty (Discrete (AxiomFamily I) × (I.obj S).Mod) :=
  fun M => M.2 ∈ (I.obj S).modelsOf (M.1.as.obj S)

abbrev Model (S : Sign) := (compatible I S).FullSubcategory

def label {S : Sign} (M : Model I S) : AxiomFamily I := M.obj.1.as

def underlying (S : Sign) : Model I S ⥤ (I.obj S).Mod :=
  (compatible I S).ι ⋙ CategoryTheory.Prod.snd _ _

/-- Ordinary sentences and requirements on the declared axiom family. -/
abbrev Sentence (S : Sign) := (I.obj S).Sen ⊕ AxiomFamily I

def room (S : Sign) : Room.{0, m, n} where
  Sen := Sentence I S
  Mod := Cat.of (Model I S)
  Sat M := Sum.elim ((I.obj S).Sat M.obj.2) (fun A => A ≤ label I M)

variable {S T U : Sign}

/-- Stability of the *chosen* family makes every reduct legal. -/
def reduct (f : S ⟶ T) : Model I T ⥤ Model I S :=
  (compatible I S).lift ((compatible I T).ι ⋙ (𝟭 _).prod (I.map f).mod)
    (fun M φ hp => ((I.map f).sat M.obj.2 φ).mp (M.property _ ((label I M).map f hp)))

def corridor (f : S ⟶ T) : room I S ⟶ room I T where
  sen := Sum.map (I.map f).sen id
  mod := reduct I f
  sat M p := by
    cases p with
    | inl φ => exact (I.map f).sat M.obj.2 φ
    | inr _ => rfl

theorem reduct_id (S : Sign) : reduct I (𝟙 S) = 𝟭 _ :=
  Theory.lift_ι_comp_eq_id _ _ (by rw [I.map_id]; rfl) _

theorem reduct_comp (f : S ⟶ T) (g : T ⟶ U) :
    reduct I (f ≫ g) = reduct I g ⋙ reduct I f :=
  Theory.lift_ι_comp_eq_comp _ _ _ _ _ _ (by rw [I.map_comp]; rfl) _ _ _

/-- Signature translation preserves the entire requirement, including its scope. -/
def rooms : Sign ⥤ Room.{0, m, n} where
  obj := room I
  map := corridor I
  map_id S := Room.hom_ext (by
    change Sum.map (I.map (𝟙 S)).sen id = id
    rw [I.map_id]; funext p; cases p <;> rfl) (reduct_id I S)
  map_comp f g := Room.hom_ext (by
    change Sum.map (I.map (f ≫ g)).sen id = Sum.map (I.map g).sen id ∘ Sum.map (I.map f).sen id
    rw [I.map_comp]; funext p; cases p <;> rfl) (reduct_comp I f g)

abbrev inst : Inst := ⟨Sign, rooms I⟩

/-- Use only ordinary sentences and forget the chosen family on models. -/
def fromBase : Inst.CoHom ⟨Sign, I⟩ (inst I) where
  Φ := 𝟭 _
  ρ :=
    { app S := ⟨Sum.inl, underlying I S, fun _ _ => Iff.rfl⟩
      naturality _ _ _ := Room.hom_ext rfl rfl }

/-- Equip every model of an extension with that exact label. -/
def tag (S : Sign) (A : AxiomFamily I) : ((institution I A).obj S).Mod ⥤ Model I S :=
  (compatible I S).lift (((Functor.const _).obj (Discrete.mk A)).prod' (forget I S A))
    (models_axioms I S)

end Silmaril.Logic.Institution.AxiomFamily.Labelled
