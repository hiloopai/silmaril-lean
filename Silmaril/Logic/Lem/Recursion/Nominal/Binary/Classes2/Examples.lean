module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2.Input
public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Targets
public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written.Read
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The recovered Classes2 function at both selections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 40000

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

variable (isa : Bool)
def prepared := (Shallow.success (Standard.prepare (target isa) inputs.val) (by cases isa <;> lem_rfl)).val
abbrev policy := (rules (prepared isa).groups (target isa)).union (prepared isa).rules rfl
def source := inputs.link (policy isa) (prepared isa).types (adapter (prepared isa)).hooks
  (by cases isa <;> lem_rfl)
abbrev dev := (source isa).development
def selectedPart : Component (rules (prepared isa).groups (target isa)) (policy isa) (prepared isa).types :=
  Component.left (a := rules (prepared isa).groups (target isa)) (b := (prepared isa).rules) rfl
def std : Component (prepared isa).rules (policy isa) (prepared isa).types :=
  Component.right (a := rules (prepared isa).groups (target isa)) (b := (prepared isa).rules) rfl

def key : Elaboration.Key := ["Classes2", "to_num_bintree"]
def cls := (prepared isa).classes.trans (std isa)
def linked := (check? (selectedPart isa) (cls isa) (dev isa) key).get (by cases isa <;> lem_rfl)
attribute [local irreducible] prepared source linked
abbrev tree := (linked isa).layout.tree
abbrev world := (dev isa).world
abbrev ops := (linked isa).ops

/-- Check the original Whole job at its actual predecessor. -/
theorem written :
    (CrossTarget.Scheduled.sites (dev isa).files).any (fun a =>
      (a.pub.values.map a.scope.key).contains key &&
      ((Written.bundle (selectedPart isa) (cls isa)).install
        (a.through.rules_eq.symm.trans (dev isa).files.extension.rules_eq)
        (a.through.types_eq.symm.trans (dev isa).files.extension.types_eq) a.install).isSome) := by
  cases isa <;> lem_rfl

theorem equations : (ops isa).Correct (linked isa).h (linked isa).fn.value :=
  (linked isa).equations

theorem translated :
    letI := (world isa).types
    ClosedTargets ((ops isa).sides (constructorsOf (prepared isa) (std isa) (dev isa) (linked isa).h).hom
      (linked isa).fn.sym) (world isa).runtime :=
  (linked isa).targets (std isa)

end Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2
