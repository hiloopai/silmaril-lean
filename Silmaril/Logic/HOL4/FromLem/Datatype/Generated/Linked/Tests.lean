module

import Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Linked.Thms
import Silmaril.Logic.HOL4.FromLem.Names.Pin
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Kernel check of a simultaneous declaration with a constructor rename -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Tests

open Lem
open Lem.Datatype.Adapter (anchor)
open scoped Lem.Shallow

private def files := lem_files% [
  "toy.lem" => "type left = Stop | Step of right and right = Back of left
declare {hol} rename function Stop = Halt"]

variable (q : (D : Core.TypeModel) → Lem.Standard.Predicates D)
private def d := files.standardWith .hol (some q) (by lem_rfl)
attribute [local irreducible] d

private def k := ((d q).prepared.groups.families.head?.get (by lem_rfl)).schema
private def l : QName := ⟨"toy", "left"⟩
private def r : QName := ⟨"toy", "right"⟩

variable {O : TypeOps} (B : Library O) (hl : O l = none) (hr : O r = none)
private def lp : B.Pin :=
  ⟨⟨⟨["Toy"], "left", 0, 0⟩, anchor⟩, l, by decide, by decide, by decide, by decide, hl⟩
private def rp : (lp B hl).library.Pin :=
  ⟨⟨⟨["Toy"], "right", 0, 0⟩, anchor⟩, r, by decide, by decide, by decide, by decide, hr⟩
private def plan : Mapping.Plan :=
  ⟨[⟨["Toy", "Stop"], ⟨"toy", "Halt"⟩, .renamed⟩,
    ⟨["Toy", "Step"], ⟨"toy", "Step"⟩, .generated⟩,
    ⟨["Toy", "Back"], ⟨"toy", "Back"⟩, .generated⟩], by decide⟩

private def result (old : List QName) :=
  published? (d q) (k q) (rp B hl hr).library "toy" old plan (.empty _)

private theorem accepted : (result q B hl hr []).isSome := by lem_rfl

example : (result q B hl hr [r]).isNone := by lem_rfl

private def clash : FreshName (Signature.empty (rp B hl hr).ops) :=
  ⟨⟨"toy", "Halt"⟩, by decide, rfl⟩

example : (published? (d q) (k q) (rp B hl hr).library "toy" [] plan
    ((clash B hl hr).declare (.ground .bool))).isNone := by lem_rfl

private def checked := (result q B hl hr []).get (accepted q B hl hr)

example (sep : B.Separated) :
    let g := checked q B hl hr
    ∃ N : Model g.intro.target, ∀ σ, Implements g.intro.bindings g.exported.layout N σ := by
  obtain ⟨F, h⟩ := realize_types ((rp B hl hr).separated ((lp B hl).separated sep)) (d q).development.world.types
  obtain ⟨N, _, all, _⟩ := (checked q B hl hr).expands (Model.empty F) h
  exact ⟨N, all⟩

-- The shared declaration rule also handles a single inductive member.
private def unary := lem_files% [
  "toy.lem" => "type left = Stop | Step of left
declare {hol} rename function Stop = Halt"]

private def single := unary.standardWith .hol (some q) (by lem_rfl)
attribute [local irreducible] single

private def one := ((single q).prepared.groups.families.head?.get (by lem_rfl)).schema
private def first : Mapping.Plan := ⟨plan.val.take 2, by decide⟩

example : (published? (single q) (one q) (lp B hl).library "toy" [] first (.empty _)).isSome := by lem_rfl

end Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Tests
