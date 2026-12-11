module

public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Input
public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Targets
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The recovered Cmm function at both selections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Cmm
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

def key : Elaboration.Key := ["Cmm", "apply_tree"]
def linked := (check? (selectedPart isa) (dev isa) key).get (by cases isa <;> lem_rfl)
attribute [local irreducible] prepared source linked
abbrev tree := (linked isa).layout.tree
abbrev world := (dev isa).world
abbrev u := (linked isa).exports

theorem equations :
    letI := (world isa).types
    (tree isa).Equations (u isa).h Fin.elim0
      ((world isa).runtime All.scheme (u isa).all (fun _ => (tree isa).edge.denote Fin.elim0))
      ((world isa).runtime (tree isa).scheme (u isa).fn Fin.elim0) :=
  (u isa).equations Fin.elim0

theorem translated :
    letI := (world isa).types
    ClosedTargets ((u isa).sides (constructors (prepared isa) (std isa) (dev isa) (u isa).h).hom)
      (world isa).runtime :=
  (linked isa).targets (std isa)

end Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Cmm
