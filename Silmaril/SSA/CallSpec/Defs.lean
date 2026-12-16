module

public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms
public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms
public import Silmaril.Logic.Hoare.CallSpec.Defs

/-! # Unary calls in Neel Krishnaswami's λ_iter

Use the existing typed terms and their interpretation in types and
relations. See NOTICES/KrishnaswamiSSA for the calculus and model. -/

@[expose] public section

namespace Silmaril.SSA.CallSpec

open _root_.SSA CategoryTheory Logic.Hoare

/-- All pure terms with one free variable, indexed by its type and the result type. -/
abbrev unary (S : Sig) := Typed.Program.of (fun X Y : S.Ty => Tm S .pure [X] Y)

/-- Select the actual pure denotation, removing the empty context component. -/
def select {S : Sig} (I : Interp S TypeModel.rel.{0}) :
    Implementation.Selection (unary S) Logic.Hoare.CallSpec.functions where
  input := I.ty
  output := I.ty
  code t a := I.interpP t (⟨⟩, a)

inductive Port where
  | arg
  | result

/-- One pure function and one nullary, effectful request. -/
abbrev signature : Sig where
  Base := Port
  POp := Unit
  EOp := Unit
  psrc _ := .base .arg
  ptrg _ := .base .result
  esrc _ := .unit
  etrg _ := .base .arg

def model {A B : Type} (f : A → B) (replies : Set A) : Interp signature TypeModel.rel where
  base := fun | .arg => A | .result => B
  pop _ := ↾f
  eop _ _ := replies

def applyArg : Tm signature .pure [.base .arg] (.base .result) :=
  .pop () (.var .z)

/-- Bind a single reply, retaining it alongside the computed result. -/
def readThen : Tm signature .imp [] (.prod (.base .arg) (.base .result)) :=
  .let_ (.eop () .unit) (.pair (.var .z) (.pop () (.var .z)))

def outcomes {A B : Type} (f : A → B) (replies : Set A) : Set (A × B) :=
  (model f replies).interp readThen ⟨⟩

end Silmaril.SSA.CallSpec
