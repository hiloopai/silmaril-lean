module

public import Silmaril.Calculi.Forth.ForspBridge.Category.Thms
public import Silmaril.Calculi.Forth.ForspBridge.Relational.Defs
public import Silmaril.Calculi.Forth.Institution.Observed.Defs
public import Silmaril.Calculi.ForspCategory.Institution.Defs

/-! # Paired models for Forth and its Forsp calling convention -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ForspBridge
open CategoryTheory

variable {A N P W : Type}

/-- Use the whole guest input and output, accepting only represented exits. -/
def view (T : Embedding.Target A N P) :
    ForspCategory.View (Embedding.Symbol N) A (Embedding.Op P) W
      (Effects.Store A W) (Effects.Reply A W) :=
  ⟨fun s t => store T s = t, fun _ _ o r => Represents T r o⟩

/-- A public alphabet can name part of a larger concrete system. The
finite dictionary must implement exactly its lookup and flag test. -/
structure Model (X : Vocabulary) where
  guest : Institution.Model X.alphabet Institution.System.sig
  injective : Function.Injective guest.names.name
  [eqName : DecidableEq guest.target.sig.Name]
  target : Embedding.Target guest.target.sig.Atom guest.target.sig.Name guest.target.sig.Op
  implements : guest.target.rules = source target

attribute [instance] Model.eqName

namespace Model
variable {X Y : Vocabulary}

/-- Every finite dictionary and arbitrary primitive specification give a model. -/
def concrete [DecidableEq N] (T : Embedding.Target A N P) (spec : Effects.PrimSpec A P W) :
    Model ⟨⟨A, N, P⟩⟩ where
  guest := Institution.Model.concrete Institution.System.sig ⟨⟨A, N, P⟩, W, source T, spec⟩
  injective := fun _ _ h => h
  eqName := (inferInstance : DecidableEq N)
  target := T
  implements := rfl

def reduct (σ : X ⟶ Y) (M : Model Y) : Model X where
  guest := M.guest.reduct σ.val
  injective := M.injective.comp σ.property
  eqName := M.eqName
  target := M.target
  implements := M.implements

def host (M : Model X) : ForspCategory.Model (signature X.alphabet) where
  S := Embedding.Symbol M.guest.target.sig.Name
  D := M.guest.target.sig.Atom
  P := Embedding.Op M.guest.target.sig.Op
  W := M.guest.target.World
  rules := rules
  spec := liftSpec M.target M.guest.target.spec
  names := liftNames M.guest.names M.injective
  I := M.guest.target.Store
  O := M.guest.target.Reply
  view := view M.target

end Model

/-- Compile both sides of an equation or a refinement. -/
def sentence {X : Alphabet} : Institution.Sentence X → ForspCategory.Sentence (signature X) :=
  Silmaril.Logic.Institution.Observational.Sentence.map program

end Silmaril.Calculi.Forth.ForspBridge
