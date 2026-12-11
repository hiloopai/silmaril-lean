module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Linked
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Equations with the decreasing argument before an extra parameter -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Split.Example
open Elaboration
open scoped Shallow
set_option maxRecDepth 48000

def inputs := lem_files% [
  "syntax.lem" => "type series = Nil | Next of bool * series",
  "walk.lem" => "open import Syntax
let rec push (Next x xs) last = Next x (push xs last)
and push Nil y = Next y Nil"]

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
variable (isa : Bool)
def prepared := (Shallow.success (Standard.prepare (target isa) inputs.val) (by cases isa <;> lem_rfl)).val
abbrev policy := (rules (prepared isa).groups (target isa)).union (prepared isa).rules rfl

def source := inputs.link (policy isa) (prepared isa).types (adapter (prepared isa)).hooks
  (by cases isa <;> lem_rfl)
def site := (site? (source isa).development ["Walk","push"]).get (by cases isa <;> lem_rfl)

theorem linked : Nonempty (Linked (site isa) (prepared isa).groups) :=
  (site isa).linked (.adapter _)

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Split.Example
