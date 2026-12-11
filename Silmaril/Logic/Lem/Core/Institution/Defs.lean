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

/-- Both type operators and globals vary. A term-fragment map leaves
the type interpretation unchanged. -/
structure Interpretation (F : Fragment) where
  types : TypeModel
  terms : @Model types F

def Interpretation.reduct (f : Hom F G) (M : Interpretation G) : Interpretation F :=
  ⟨M.types, @Model.reduct M.types F G f M.terms⟩

def Sentence.holds (M : Interpretation F) (p : Sentence F) : Prop :=
  letI := M.types
  ∀ (δ : TyEnv p.params) (ρ : Env δ p.ctx), p.body.eval M.terms δ ρ = true

theorem Sentence.holds_map (f : Hom F G) (M : Interpretation G) (p : Sentence F) :
    (p.map f).holds M ↔ p.holds (M.reduct f) := by
  simp only [holds, map, Interpretation.reduct, Term.eval_map]
  rfl

/-- Models interpret nominal type operators and globals. Model arrows are equalities. -/
def plain : Silmaril.Inst.Plain Fragment where
  Sen := Sentence
  map := Sentence.map
  map_id _ p := by cases p; simp [Sentence.map, CategoryTheory.CategoryStruct.id, Term.map_id]
  map_comp f g p := by
    cases p
    simp [Sentence.map, CategoryTheory.CategoryStruct.comp, Term.map_comp]
  Mod := Interpretation
  reduct := Interpretation.reduct
  reduct_id _ _ := rfl
  reduct_comp _ _ _ := rfl
  Sat := Sentence.holds
  sat_map := Sentence.holds_map

abbrev institution := plain.toInst

end Silmaril.Logic.Lem.Core
