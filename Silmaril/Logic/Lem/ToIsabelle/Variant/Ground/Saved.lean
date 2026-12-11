module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Programs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Automatic comparison of the saved Vine definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Saved
open Datatype.Indexed.Ground.Client
open Programs (v k grp slot names named unary leaf rise load ret)
open scoped Shallow
set_option maxRecDepth 30000
attribute [local irreducible] d Variant.Indexed.Example.d checked Variant.Indexed.Example.g

/-- Both linkers consume the same module bytes. Only the imports differ. -/
def garden := lem_files% ["garden.lem" =>
"open import Client
let plant (b : bool) = if b then bud true else fallen
let swap (b : bool) = if b then fallen else bud true
"]

def before := garden.resume original (by lem_rfl)
def after := garden.resume d (by lem_rfl)

theorem linked : Standard.linkAfter original (files garden) = .ok before ∧
    Standard.linkAfter d (files garden) = .ok after :=
  ⟨garden.resume_ok _ _, garden.resume_ok _ _⟩

attribute [local irreducible] before after

abbrev sw := before.development.world
abbrev tw := after.development.world
abbrev L := Variant.Indexed.Example.g.schema

theorem indexed : Standard.Variant.Indexed.Exported sw L :=
  ((Standard.Variant.Indexed.exports? before L).get (by lem_rfl)).down

theorem regular : Variant.Exported tw (schema checked) :=
  ((exports? checked after).get (by lem_rfl)).down

theorem agree : Datatype.Agrees L.header.old tw.types sw.types := by
  lem_show Datatype.Agrees L.header.old Programs.tw.types Programs.sw.types
  exact same

abbrev lib := Recursion.Ranked.library sw (by rw [before.development.files.extension.rules_eq]; rfl)
abbrev reg := Recursion.Ranked.library tw (by rw [after.development.files.extension.rules_eq]; rfl)

abbrev T := Shape plan.names.length
abbrev root : T := .site v
abbrev child : T := .site k
def ids := Names.plan agree indexed.layout regular.layout
abbrev Rule := Binding sw tw ids

variable {i : plan.header.Index} (c : grp.Tag i) {name : String} (pub : named c name)
  (a : T) (ok : Programs.arg c = a.types (object same Programs.S Programs.R))

include ok in
theorem fieldAt (j : grp.Slot i c) :
    a.types (object agree indexed.layout regular.layout) = field agree indexed.layout regular.layout i c j := by
  have e : j = slot c := Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq j.isLt (unary i c)))
  subst j; lem_show a.types (object same Programs.S Programs.R) = Programs.arg c; exact ok.symm

def constructor (channel : Standard.Variant.Indexed.Ground.Channel) : Rule :=
  Standard.Variant.Indexed.Ground.binding checked i c pub before after indexed regular agree
    (fun _ => a) (fieldAt c a ok) channel

def constructors (channel : Standard.Variant.Indexed.Ground.Channel) : List Rule :=
  [constructor leaf names.1 .bool Programs.leafType channel,
   constructor rise names.2.1 (.prod .bool child) Programs.riseType channel,
   constructor load names.2.2.1 (.prod .bool .bool) Programs.loadType channel,
   constructor ret names.2.2.2 (.list root) Programs.backType channel]

def data : List Rule :=
  [Binding.pair ids lib reg .bool .bool, Binding.pair ids lib reg .bool child,
   Binding.nil ids lib reg root, Binding.cons ids lib reg root]

def rules := constructors .adapter ++ data

def check? (rs : List Rule) (s : String) (t : T) :=
  checkSaved? ids rs ["Client", s] t

def bud? := check? rules "bud" (.arr .bool root)
def fallen? := check? rules "fallen" root

def imported? : Option (List Rule) := do
  let a ← bud?
  let b ← fallen?
  return [a.binding ids (.arr .bool root), b.binding ids root, Binding.cond ids lib reg root]

def garden? (key : String) := do
  let rs ← imported?
  checkSaved? ids rs ["Garden", key] (.arr .bool root)

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Saved
