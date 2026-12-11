module

public import Silmaril.Logic.Isabelle.Logics.Cube.Syntax
public import Silmaril.Logic.Isabelle.Logics.Ground.Thms
import Silmaril.Proofs.Logic.Isabelle.Logics.Cube.Basic

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.Cube

open Silmaril.Calculi.LambdaCube CategoryTheory Institution

universe u

theorem quote_injective : Function.Injective quote :=
  Proofs.Logic.Isabelle.Logics.Cube.quote_inj

def code : Judgment ↪ ℕ := (⟨quote, quote_injective⟩ : Judgment ↪ Quote).trans Quote.code

abbrev sentence := Ground.sentence code

def presentation (c : Corner) (p : Profile) : Axioms := Ground.axioms (system c p) code

abbrev institution (c : Corner) (p : Profile) := Isabelle.family.{u}.obj (presentation c p)

/-- The theory outside any locale has only the ss formation and abstraction rules. -/
def axioms : Isabelle.Axioms := presentation .stlc .source

abbrev inst := Isabelle.family.{u}.obj axioms

/-- The same judgments and codes are used on every edge of the cube. -/
def inclusion {c d : Corner} {p q : Profile} (h : c ≤ d) (hp : p = .source → q = .source) :
    (system c p).Hom (system d q) where
  f := id
  rule := id
  map_instance _ _ _ g := by
    rw [List.map_id]
    exact Proofs.Logic.Isabelle.Logics.Cube.step_mono h hp g

theorem presentation_le {c d : Corner} {p q : Profile} (h : c ≤ d)
    (hp : p = .source → q = .source) : presentation c p ≤ presentation d q :=
  Ground.axioms_le (inclusion h hp) (fun _ => rfl)

/-- The whole locale diagram, with identity on syntax and restriction of models. -/
def locales (p : Profile) : Corner ⥤ Axioms :=
  (show Monotone (fun c => presentation c p) from fun _ _ h => presentation_le h id).functor

def institutions (p : Profile) := locales p ⋙ Isabelle.family.{u}

/-- Pure consequence between quotations of entire, possibly open, judgments. -/
abbrev proves (c : Corner) (p : Profile) (H : List Judgment) (j : Judgment) :=
  (Isabelle.logic.{0} (presentation c p)).Derives Ground.signature
    (sentence '' {a | a ∈ H}) (sentence j)

/-- Source β can expand a typable subject with a non-typable argument. -/
def expansion : Term := .app (.lam (.sort .box) (.sort .star)) (.sort .box)

end Silmaril.Logic.Isabelle.Logics.Cube
