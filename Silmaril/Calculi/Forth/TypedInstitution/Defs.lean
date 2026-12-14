module

public import Silmaril.Calculi.Forth.TypedInstitution.Programs.Thms
public import Silmaril.Calculi.Forth.Institution.Thms

/-! # Typed Forth equations and refinements

Both sides have the same input and output shape. A model interprets public
words in a typed concrete language. Observations can depend on both shapes. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory Silmaril.Logic.Institution
open Typed (Shape)

universe u v
variable {T : Type} {X Y : Signature T} {k : Fragment} {i o : Shape T}

structure Sentence (k : Fragment) (X : Signature T) where
  input : Shape T
  output : Shape T
  assertion : Observational.Sentence (Arrow k X input output)

def translate (f : X ⟶ Y) (s : Sentence k X) : Sentence k Y :=
  ⟨s.input, s.output, s.assertion.map (Arrow.map f)⟩

def Sentence.erase (s : Sentence k X) : Institution.Sentence X.alphabet :=
  s.assertion.map Arrow.code

def Sentence.include (s : Sentence .finite X) : Sentence .general X :=
  ⟨s.input, s.output, s.assertion.map Arrow.include⟩

variable {D : Type u} {sig : D → Signature T}

/-- A model can resolve private names and provide extra primitive profiles. -/
structure Model (X : Signature T) (sig : D → Signature T) where
  target : D
  names : X ⟶ sig target

def Model.concrete (sig : D → Signature T) (d : D) : Model (sig d) sig :=
  ⟨d, 𝟙 _⟩

def Model.reduct (f : X ⟶ Y) (m : Model Y sig) : Model X sig :=
  ⟨m.target, f ≫ m.names⟩

def Model.erase (m : Model X sig) : Institution.Model X.alphabet (Signature.alphabet ∘ sig) :=
  ⟨m.target, m.names.map⟩

def Model.semantics (m : Model X sig) {C : Type*} [Category* C]
    (F : Programs k (sig m.target) ⥤ C) : Programs k X ⥤ C :=
  rename k m.names ⋙ F

structure Observation (k : Fragment) (sig : D → Signature T) where
  Result : D → Shape T → Shape T → Type v
  behavior : (d : D) → {i o : Shape T} → Arrow k (sig d) i o → Set (Result d i o)

/-- Observe the arrows of categorical interpretations. A view can retain inputs,
outputs, traces or state. Satisfaction does not require a congruence. -/
def Observation.ofFunctor {C : D → Type*} [∀ d, Category* (C d)]
    (F : ∀ d, Programs k (sig d) ⥤ C d) (R : D → Shape T → Shape T → Type v)
    (view : ∀ d i o, ((F d).obj ⟨i⟩ ⟶ (F d).obj ⟨o⟩) → Set (R d i o)) : Observation k sig :=
  ⟨R, fun d i o a => view d i o ((F d).map a.hom)⟩

def Model.behavior (m : Model X sig) (B : Observation k sig) (a : Arrow k X i o) :
    Set (B.Result m.target i o) :=
  B.behavior m.target (a.map m.names)

def Model.Sat (m : Model X sig) (B : Observation k sig) (s : Sentence k X) : Prop :=
  s.assertion.Holds (m.behavior B)

def Observation.finite (B : Observation .general sig) : Observation .finite sig :=
  ⟨B.Result, fun d _ _ a => B.behavior d a.include⟩

end Silmaril.Calculi.Forth.TypedInstitution
