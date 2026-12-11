module

public import Silmaril.Logic.Lem.Recursion.Examples.Machine.Input
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Typed PPC exports and their source constraints -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Machine
open Core
open scoped Shallow
set_option maxRecDepth 60000

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
def key (x : String) : Elaboration.Key := ["MachineDefUtils", x]

abbrev elt : Ty 1 := .param 0
abbrev state := Library.Collections.set elt
abbrev seq := Ty.list elt
def optTy : Ty 2 :=
  .arr (.arr (.param 0) (Library.Structural.Maybe.ty (.param 1))) (.arr (.list (.param 0)) (.list (.param 1)))
def posTy : Ty 1 := .arr seq (.arr elt (.arr .nat (Library.Structural.Maybe.ty .nat)))
def takeTy : Ty 1 := .arr .nat (.arr seq (.arr seq (.prod seq seq)))

def fixSig := Library.Collections.project {erased := [Library.Collections.setType]}
  (Spine.Ordered.Qualified.scheme ⟨Library.Collections.setType, 0⟩ (Iteration.countdown state))
def posSig := Spine.Ordered.Qualified.scheme ⟨Library.Lists.eqClass, 0⟩ posTy

noncomputable section
variable (isa : Bool)

def prepared := Shallow.success (Standard.prepare (target isa) inputs.val (profile := Standard.mathematical (target isa)))
  (by cases isa <;> lem_rfl)
def project := inputs.start (prepared isa).val (by cases isa <;> lem_rfl)
abbrev types := (project isa).prepared.types

theorem linked_ok :
    Standard.linkSources (target isa) sources (profile := Standard.mathematical (target isa)) = .ok (project isa) :=
  inputs.start_standard_ok (prepared isa).property _

end
end Silmaril.Logic.Lem.Recursion.Examples.Machine
