module

public import Silmaril.SSA.MLIR.Institution.Syntax.Defs
public import Silmaril.Semantics.ModuleTranslation.Total.Defs

/-! Typed block families and return observations for the pure MLIR institution. -/

@[expose] public section

namespace Silmaril.MLIR.Institution.Return

open CategoryTheory Silmaril.Semantics.ModuleTranslation Silmaril.Logic.Institution

variable {withRegions : Bool} {S T : Signature withRegions}

/-- Inputs and ordered returns of a block form its body index. -/
abbrev Index (S : Signature withRegions) := Syntax.Context S × Syntax.Context S

def mapIndex (f : S ⟶ T) (i : Index S) : Index T :=
  ((Syntax.map f).obj i.1, (Syntax.map f).obj i.2)

def blocks (S : Signature withRegions) : BodyFamily (Index S) :=
  ⟨fun i => Block S i.1.ty i.2.ty⟩

/-- A typed block maps forward into a target block at the translated index.
Restriction alone only supplies the codomain family of this map. -/
def mapBlock (f : S ⟶ T) (i : Index S) (b : blocks S i) : blocks T (mapIndex f i) :=
  (Syntax.map f).map b

/-- Package the MLIR block family as an object of the total category. -/
def total (S : Signature withRegions) : BodyFamily.Total.{0,0} := ⟨Index S, blocks S⟩

/-- The total arrow is the graph of the forward translation over its index map. -/
def blockArrow (f : S ⟶ T) : total S ⟶ total T :=
  BodyFamily.Total.ofFunction (mapIndex f) (mapBlock f)

/-- A return observation compares typed result tuples for every input assignment.
It also records an initial and final ambient state, required to agree in this pure profile. -/
structure Sentence (S : Signature withRegions) (State : Type) where
  result : Equation S
  initial : State
  final : State

variable {State : Type}

def Sentence.map (f : S ⟶ T) (φ : Sentence S State) : Sentence T State :=
  ⟨φ.result.map f, φ.initial, φ.final⟩

def Sentence.Holds (M : Model S) (φ : Sentence S State) : Prop :=
  φ.result.Holds M ∧ φ.final = φ.initial

def room (S : Signature withRegions) (State : Type) : Room.{0, 1, 1} where
  Sen := Sentence S State
  Mod := (Institution.room S).Mod
  Sat M := Sentence.Holds M.as

end Silmaril.MLIR.Institution.Return
