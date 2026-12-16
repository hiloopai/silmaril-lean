module

public import Silmaril.Logic.Hoare.Transport.Rules
public import Mathlib.CategoryTheory.Widesubcategory

/-! # The category of typed logics and its wide subcategory of exact arrows -/

@[expose] public section

namespace Silmaril.Logic.Hoare.Transport

open Typed CategoryTheory

universe u v w a b

/-- A program family with a chosen semantic logic. Several systems can
share the very same syntax. No global instance on the syntax is needed. -/
structure System where
  program : Program.{u, v, w}
  logic : HoareLogic.{u, v, w, a, b} program

abbrev System.of {P : Program} (S : HoareLogic P) : System := ⟨P, S⟩

instance System.category : Category System.{u, v, w, a, b} where
  Hom S T := Refinement S.logic T.logic
  id S := Refinement.id S.logic
  comp := Refinement.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The property defining Mathlib's `WideSubcategory exactArrows`. -/
def exactArrows : MorphismProperty System.{u, v, w, a, b} :=
  fun _ _ f => Exact f

instance : exactArrows.IsMultiplicative where
  id_mem S := Exact.id S.logic
  comp_mem _ _ hf hg := Exact.comp hf hg

variable {S T U : System.{u, v, w, a, b}}

/-- A sentence asks for partial or total correctness with the actual
indexed precondition, code and postcondition. -/
structure Sentence (S : System.{u, v, w, a, b}) where
  total : Bool
  {input : S.program.Input}
  {output : S.program.Output}
  pre : S.logic.Pre input
  code : S.program.Code input output
  post : S.logic.Post input output

def Sentence.Valid (s : Sentence S) : Prop :=
  if s.total then TotalCorrectness S.logic s.pre s.code s.post
  else PartialCorrectness S.logic s.pre s.code s.post

def Sentence.map (f : S ⟶ T) (s : Sentence S) : Sentence T :=
  ⟨s.total, f.pre s.pre, f.code s.code, f.post s.post⟩

@[simp] theorem Sentence.map_id (s : Sentence S) : s.map (𝟙 S) = s := rfl

@[simp] theorem Sentence.map_comp (f : S ⟶ T) (g : T ⟶ U) (s : Sentence S) :
    s.map (f ≫ g) = (s.map f).map g := rfl

theorem Sentence.Valid.map {s : Sentence S} (hs : s.Valid) (f : S ⟶ T) :
    (s.map f).Valid := by
  rcases s with ⟨_ | _, p, c, q⟩
  · exact f.mapPartial hs
  · exact f.mapTotal hs

/-- Reflection on precisely the translated judgments. -/
theorem Exact.valid_iff {f : S ⟶ T} (hf : Exact f) (s : Sentence S) :
    (s.map f).Valid ↔ s.Valid := by
  rcases s with ⟨_ | _, p, c, q⟩
  · exact hf.partial_iff
  · exact hf.total_iff

end Silmaril.Logic.Hoare.Transport
