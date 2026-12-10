module

public import Silmaril.Logic.Lem.Core.Thms
public import Silmaril.Logic.Inst.Builders.Core.Defs

/-! # Boolean assertions over total Lem fragments -/

@[expose] public section

namespace Silmaril.Logic.Lem.Core

instance : CategoryTheory.Category Fragment where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

/-- Universal closure over the type parameters and the displayed term context. -/
structure Sentence (F : Fragment) where
  params : Nat
  depth : Nat
  ctx : Ctx params depth
  body : Term F ctx .bool

variable {F G : Fragment}

def Sentence.map (f : Hom F G) (p : Sentence F) : Sentence G :=
  ⟨p.params, p.depth, p.ctx, p.body.map f⟩

def Sentence.holds (M : Model F) (p : Sentence F) : Prop :=
  ∀ (δ : TyEnv p.params) (ρ : Env δ p.ctx), p.body.eval M δ ρ = true

theorem Sentence.holds_map (f : Hom F G) (M : Model G) (p : Sentence F) :
    (p.map f).holds M ↔ p.holds (M.reduct f) := by
  simp only [holds, map, Term.eval_map]

/-- Models vary the interpretations of the globals. Model arrows are equalities. -/
def plain : Silmaril.Inst.Plain Fragment where
  Sen := Sentence
  map := Sentence.map
  map_id _ p := by cases p; simp [Sentence.map, CategoryTheory.CategoryStruct.id, Term.map_id]
  map_comp f g p := by
    cases p
    simp [Sentence.map, CategoryTheory.CategoryStruct.comp, Term.map_comp]
  Mod := Model
  reduct := Model.reduct
  reduct_id _ _ := rfl
  reduct_comp _ _ _ := rfl
  Sat := Sentence.holds
  sat_map := Sentence.holds_map

abbrev institution := plain.toInst

end Silmaril.Logic.Lem.Core
