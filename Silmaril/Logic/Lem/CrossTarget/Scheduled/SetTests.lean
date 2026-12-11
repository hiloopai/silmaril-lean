module

import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Recursive
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
meta import Lean.Util.CollectAxioms

/-! # A change of supplier that preserves Set.bigunionMap -/

namespace Silmaril.Logic.Lem.CrossTarget.Scheduled.SetTests
open Elaboration
open scoped Shallow
set_option maxRecDepth 60000

-- Original class, instances and Set operations from Lem 3802cb04
-- (NOTICES/Lem/LICENSE). Reduce imports and supply a constant body
-- for the auxiliary comparison used only in the omitted method.
private def files := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT
val defaultCompare : forall 'a. 'a -> 'a -> ordering
declare hol target_rep function defaultCompare =
declare isabelle target_rep function defaultCompare =
class ( SetType 'a )
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end
default_instance forall 'a. ( SetType 'a )
  let setElemCompare = defaultCompare
end",
  "set.lem" => "open import Basic_classes
val bigunion : forall 'a. SetType 'a => set (set 'a) -> set 'a
let bigunion bs = {x | forall (s IN bs) (x IN s) | true}
val map : forall 'a 'b. SetType 'a, SetType 'b => ('a -> 'b) -> set 'a -> set 'b
let map f s = { f e | forall (e IN s) | true }
val bigunionMap : forall 'a 'b. SetType 'a, SetType 'b => ('a -> set 'b) -> set 'a -> set 'b
let inline bigunionMap f bs = bigunion (map f bs)",
  "set_extra.lem" => "open import Basic_classes Set
val setCompareBy: forall 'a. ('a -> 'a -> ordering) -> set 'a -> set 'a -> ordering
let setCompareBy cmp ss ts = EQ
instance forall 'a. SetType 'a => (SetType (set 'a))
  let setElemCompare = setCompareBy setElemCompare
end"]

noncomputable section

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def prepared (isa : Bool) := Shallow.success
  (Standard.prepare (target isa) files.val (profile := Standard.mathematical (target isa)))
  (by cases isa <;> lem_rfl)

private def project (isa : Bool) := files.start (prepared isa).val (by cases isa <;> lem_rfl)
private def d (isa : Bool) := Spine.standard (project isa)

private def a (isa : Bool) :=
  (origin? (d isa) ["Set", "bigunionMap"]).get (by cases isa <;> lem_rfl)
private def saved (isa : Bool) := (Shallow.success (a isa).check (by cases isa <;> lem_rfl)).val
private def fresh (isa : Bool) := (Shallow.success (saved isa).update (by cases isa <;> lem_rfl)).val

attribute [local irreducible] d a saved fresh

-- The second dictionary argument to Set.map has carrier set 'b.
private def goal (isa : Bool) : Classes.Goal 2 :=
  ⟨((a isa).q.needs[1]?).get (by cases isa <;> lem_rfl) |>.cls, Sugar.Sets.ty (.param 1)⟩

private def prior (isa : Bool) :=
  (Classes.Adapter.load (a isa).site.before (a isa).site.prior.context.factories).get (by cases isa <;> lem_rfl)
private def latest (isa : Bool) :=
  (Classes.Adapter.load (d isa).world (d isa).finalInventory.context.factories).get (by cases isa <;> lem_rfl)

private def chosen {F n} (rs : List (Classes.Entry F)) (g : Classes.Goal n) :
    Option {p : Classes.Evidence F g // Classes.Selected rs p} :=
  match h : Classes.resolve rs 2 g with
  | .found p => some ⟨p, Classes.resolve_selected h⟩
  | _ => none

private def first (isa : Bool) := (chosen (prior isa).val (goal isa)).get (by cases isa <;> lem_rfl)
private def last (isa : Bool) := (chosen (latest isa).val (goal isa)).get (by cases isa <;> lem_rfl)

private def default? {F n} {g : Classes.Goal n} (p : Classes.Evidence F g) := p.root.map (·.profile.isDefault)

private theorem prerequisite (isa : Bool) :
    (first isa).val.requirements = [] ∧
    (last isa).val.requirements = [⟨(goal isa).cls, 1⟩] := by cases isa <;> constructor <;> lem_rfl

private theorem slot_required (isa : Bool) {m} {Γ : Core.Ctx 2 m} (env : Classes.Given (d isa).world.frag Γ) :
    ((last isa).val.build env).isSome ↔ (env ⟨(goal isa).cls, 1⟩).isSome := by
  rw [Classes.Evidence.build_isSome, (prerequisite isa).2]
  simp only [List.mem_singleton, forall_eq]

private theorem different (isa : Bool) :
    default? ((first isa).val.map (a isa).site.through.hom) = some true ∧
    default? (last isa).val = some false := by cases isa <;> constructor <;> lem_rfl

private theorem shadowed (isa : Bool) : Shadowed (latest isa).val ((first isa).val.map (a isa).site.through.hom) := by
  apply ((a isa).site.shadowed_iff (prior isa).property (latest isa).property (first isa).property (last isa).property).mpr
  intro eq
  cases (different isa).1.symm.trans ((congrArg default? eq).trans (different isa).2)

private def providers {s} (w : World) (body : Body w.frag s) : List Key :=
  (ToHOL.refs body).filterMap fun r => match w.observe r.scheme r.sym with
    | .definition k => if k.dropLast == ["Set"] then none else some k.dropLast
    | _ => none

private theorem suppliers (isa : Bool) :
    providers (a isa).site.before (saved isa).body.term = [["Basic_classes"]] ∧
    providers (a isa).site.updated (fresh isa).term = [["Set_extra"]] := by
  cases isa <;> constructor <;> lem_rfl

private theorem switched (isa : Bool) : ((saved isa).compare? (fresh isa)).isNone := by cases isa <;> lem_rfl
private theorem expanded (isa : Bool) :
    ((saved isa).compare? (fresh isa) 1 [["Set", "bigunion"], ["Set", "map"]]).isSome := by cases isa <;> lem_rfl

private theorem preserved (isa : Bool) :
    (saved isa).source.Meaning (a isa).site.updated (a isa).site.rules (fresh isa).mixed
      ((d isa).world.runtimeAt (a isa).site.through.types_eq _ (a isa).final) :=
  (saved isa).confirmed (fresh isa) (expanded isa)

end

run_elab do
  for name in [``Site.rebuild, ``slot_required, ``shadowed, ``suppliers, ``switched, ``preserved,
      ``Origin.recursive, ``governs_collections, ``governs_unfoldr] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.CrossTarget.Scheduled.SetTests
