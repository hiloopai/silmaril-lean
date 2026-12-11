module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Peano.Defs
public import Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Defs

@[expose] public section

/-! # The datatype declaration from tests/backends/indreln2.lem -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Peano

open Lem

def source := "type nat = Z | S of nat"

def elaborate (f : Surface.File) : Option Lem.Datatype.Adapter.Schema := do
  let [⟨_, .types ds⟩] := f.decls | none
  let batch ← (Lem.Datatype.Source.elaborate ["Indreln2"] .initial ds).toOption
  return Lem.Datatype.Adapter.schema batch

def parseGroup := (Surface.parseFile source).toOption.bind elaborate

variable {O : TypeOps} (B : Library O) (fresh : O head = none)

def generate := Generated.check group Fin.elim0 (pin B fresh).library "indreln2" [] [] plan (.empty _)

/-- Check the complete target snapshot and the keys used by the explicit
translation of the two constructors. -/
def GeneratedHere : Prop :=
  ∃ g, generate B fresh = some g ∧ g.target = sig B fresh ∧
    (g.bindings root base).route = z ∧ (g.bindings root step).route = s

end Silmaril.Logic.HOL4.FromLem.Datatype.Peano
