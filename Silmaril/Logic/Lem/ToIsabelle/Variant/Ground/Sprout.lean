module

public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Guard
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Instance
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Programs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Instantiate two polymorphic clients of the original indexed datatype -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Sprout
open Core Datatype.Indexed.Ground.Client
open Programs (v leaf)
open scoped Shallow
set_option maxRecDepth 30000
attribute [local irreducible] d Variant.Indexed.Example.d checked Variant.Indexed.Example.g

def poly := lem_files% ["sprout.lem" =>
"open import Vine
val tip : forall 'a. 'a -> vine 2 'a
let tip x = Leaf x
val pick : forall 'a. 'a -> vine 2 'a -> 'a
let pick deflt t = match t with | Leaf x -> x | _ -> deflt end
assert got : pick false (tip true)
"]

def mono := lem_files% ["sprout.lem" =>
"open import Vine
val tip : bool -> vine2
let tip x = Leaf x
val pick : bool -> vine2 -> bool
let pick deflt t = match t with | Leaf x -> x | _ -> deflt end
assert got : pick false (tip true)
"]

def before := poly.resume original (by lem_rfl)
def after := mono.resume d (by lem_rfl)

theorem linked : Standard.linkAfter original (files poly) = .ok before ∧
    Standard.linkAfter d (files mono) = .ok after :=
  ⟨poly.resume_ok _ _, mono.resume_ok _ _⟩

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

def ids := Names.plan agree indexed.layout regular.layout
abbrev root : Shape plan.names.length := .site v

theorem fieldAt (j : Programs.grp.Slot v leaf) :
    Types.bool = field agree indexed.layout regular.layout v leaf j := by
  have e : j = Programs.slot leaf := Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq j.isLt (Programs.unary v leaf)))
  subst j; lem_show Types.bool = Programs.arg leaf; exact Programs.leafType.symm

def ctor : Binding sw tw ids :=
  Standard.Variant.Indexed.Ground.binding checked v leaf Programs.names.1 before after indexed regular agree
    (fun _ => .bool) fieldAt .adapter

def test : Binding sw tw ids :=
  Standard.Variant.Indexed.Ground.tagBinding checked v leaf before after indexed regular agree

def sel : Guard.Selector sw tw ids :=
  Standard.Variant.Indexed.Ground.payloadBinding checked v leaf before after indexed regular agree
    (fun _ => .bool) fieldAt

def rules : Guard.Rules sw tw ids := ⟨lib, reg, [ctor, test], [sel]⟩

def tip? (xs : List (Ty 0)) := checkInstance? ids rules.translate? ["Sprout", "tip"] xs (.arr .bool root)
def pick? (xs : List (Ty 0)) := checkInstance? ids rules.translate? ["Sprout", "pick"] xs (.arr .bool (.arr root .bool))

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Sprout
