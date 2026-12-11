module

public import Silmaril.Calculi.ForspCategory.Alphabet.Thms
public import Silmaril.Logic.Institution.Morphism
public import Silmaril.Logic.Institution.Observational.Sentence
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Observational equations and refinements for untyped Forsp

A model interprets the signature inside a concrete machine. The machine
can have private symbols and data, and its primitives can generate arbitrary
code. Reduct changes only the interpretation of the public names.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspCategory

open CategoryTheory Forsp ForspTyped Silmaril.Logic.Institution

abbrev Sentence (A : Signature) := Observational.Sentence A.Code

variable {A B C : Signature}

def translate (σ : A ⟶ B) : Sentence A → Sentence B :=
  Observational.Sentence.map (rename σ)

/-- Concrete carrier types, rules and primitive specification, with an
interpretation of the public alphabet and a choice of observable judgments. -/
structure Model (A : Signature) where
  S : Type
  D : Type
  P : Type
  W : Type
  [eqSym : DecidableEq S]
  rules : Rules S W
  spec : PrimSpec S D P W
  names : A ⟶ (⟨S, D, P, rules.quote⟩ : Signature)
  I : Type
  O : Type
  view : View S D P W I O

attribute [instance] Model.eqSym

namespace Model

variable {S D P W I O : Type}

/-- Every primitive specification is a model over its own alphabet. -/
def concrete [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W)
    (v : View S D P W I O) : Model ⟨S, D, P, rules.quote⟩ :=
  ⟨S, D, P, W, rules, spec, 𝟙 _, I, O, v⟩

def reduct (σ : A ⟶ B) (M : Model B) : Model A :=
  { M with names := σ ≫ M.names }

/-- Retain all live and exceptional outcomes at every possible input store. -/
def full (M : Model A) : Model A :=
  { M with I := ListStore M.S M.D M.P M.W, O := Partial.Outcome M.S M.D M.P M.W,
           view := View.full }

def meaning (M : Model A) (p : A.Code) : Partial.Transformer M.S M.D M.P M.W :=
  denote M.rules M.spec (rename M.names p)

/-- The compositional semantics before restricting to the calling convention. -/
def functor (M : Model A) : A.programs ⥤ RelCat :=
  renamingFunctor M.names ⋙ semantics M.rules M.spec

def behavior (M : Model A) (p : A.Code) : Set (M.I × M.O) :=
  {io | M.view.observe (M.meaning p) io.1 io.2}

def Sat (M : Model A) : Sentence A → Prop :=
  Observational.Sentence.Holds M.behavior

theorem meaning_reduct (σ : A ⟶ B) (M : Model B) (p : A.Code) :
    (M.reduct σ).meaning p = M.meaning (rename σ p) :=
  congrArg (denote M.rules M.spec) (rename_comp σ M.names p)

theorem behavior_reduct (σ : A ⟶ B) (M : Model B) (p : A.Code) :
    (M.reduct σ).behavior p = M.behavior (rename σ p) :=
  congrArg (fun f => {io : M.I × M.O | M.view.observe f io.1 io.2}) (meaning_reduct σ M p)

theorem satisfaction (σ : A ⟶ B) (M : Model B) (φ : Sentence A) :
    M.Sat (translate σ φ) ↔ (M.reduct σ).Sat φ := by
  cases φ <;> simp only [translate, Observational.Sentence.map, Sat, Observational.Sentence.Holds,
    behavior_reduct] <;> rfl

end Model

/-- Discrete models allow all specifications, including partial and branching ones. -/
def room (A : Signature) : Room.{0, 1, 1} :=
  ⟨Sentence A, Cat.of (Discrete (Model A)), fun M => M.as.Sat⟩

def corridor (σ : A ⟶ B) : room A ⟶ room B :=
  ⟨translate σ, Discrete.functor (fun M => Discrete.mk (Model.reduct σ M)),
    fun M φ => Model.satisfaction σ M.as φ⟩

theorem translate_id (A : Signature) : translate (𝟙 A) = id := by
  rw [translate, show rename (𝟙 A) = id from funext rename_id, Observational.Sentence.map_id]

theorem translate_comp (σ : A ⟶ B) (τ : B ⟶ C) :
    translate (σ ≫ τ) = translate τ ∘ translate σ := by
  unfold translate
  rw [Observational.Sentence.map_comp, show rename (σ ≫ τ) = rename τ ∘ rename σ from
    funext (rename_comp σ τ)]

def rooms : Signature ⥤ Room.{0, 1, 1} where
  obj := room
  map := corridor
  map_id A := Corridor.ext (translate_id A) (Discrete.functor_ext fun _ => rfl)
  map_comp σ τ := Corridor.ext (translate_comp σ τ) (Discrete.functor_ext fun _ => rfl)

/-- One institution with both the equation and the inclusion sentence constructors. -/
def institution : Inst.{1, 0, 0, 1, 1} where
  Sign := Signature
  I := rooms

end Silmaril.Calculi.ForspCategory
