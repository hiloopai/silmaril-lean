module

public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Input
public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Linked
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A Boolean traversal at both selections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Example
open Elaboration
open scoped Shallow
set_option maxRecDepth 65000
def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

variable (isa : Bool)
def prepared := (Shallow.success (Standard.prepare (target isa) inputs.val) (by cases isa <;> lem_rfl)).val
abbrev policy := (rules (prepared isa).groups (target isa)).union (prepared isa).rules rfl

def source := inputs.link (policy isa) (prepared isa).types (adapter (prepared isa)).hooks
  (by cases isa <;> lem_rfl)
abbrev dev := (source isa).development
def part : Component (rules (prepared isa).groups (target isa)) (policy isa) (prepared isa).types :=
  Component.left (a := rules (prepared isa).groups (target isa)) (b := (prepared isa).rules) rfl

def key : Elaboration.Key := ["Check", "value"]
def linked := (check? (part isa) (dev isa) key).get (by cases isa <;> lem_rfl)

/-- The expression and its earlier test are recovered at their public keys. -/
def EquationsAt {v : Elaboration.Frame} {k p} (x : Exports v k p) : Prop :=
  p.Equations (I := v.types) Fin.elim0 x.h x.library.val.ops (x.prior.value Fin.elim0) (v.runtime p.scheme x.fn Fin.elim0)

theorem equations : EquationsAt (linked isa).exports :=
  (linked isa).exports.equations Fin.elim0

end Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Example
