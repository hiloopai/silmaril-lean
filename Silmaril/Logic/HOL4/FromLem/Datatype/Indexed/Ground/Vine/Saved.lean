module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client.Saved
public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Cases.Thms
public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Saved
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Programs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Generate the specialized bodies using the two HOL selections -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Saved

open Lem
open Lem.Datatype.Indexed.Ground.Client
open Lem.ToIsabelle.Variant.Ground.Example (checked plan)
open Indexed.Vine (original exports)
open HigherOrder (sw tw)
open scoped Lem.Shallow

set_option maxRecDepth 30000
attribute [local irreducible] specialized original checked after Table.erase
attribute [local irreducible] ToIsabelle.Variant.Indexed.Example.g ToIsabelle.Variant.Indexed.Example.d
attribute [local irreducible] ToIsabelle.Variant.Ground.Example.d

abbrev T := Shape plan.names.length
abbrev root : T := .site Table.i
abbrev child : T := .site Table.j
abbrev lib := Recursion.Ranked.library sw (by rw [original.development.files.extension.rules_eq]; rfl)
abbrev reg := Recursion.Ranked.library tw (by rw [specialized.development.files.extension.rules_eq]; rfl)

def ids := Lem.Datatype.Indexed.Ground.Client.Names.plan same exports.layout Table.exported.layout
abbrev Rule := Lem.Datatype.Indexed.Ground.Client.Binding sw tw ids

open ToIsabelle.Variant.Ground.Example in
/-- The constructor and its guarded payload use the same field map. -/
theorem fieldAt {i : plan.header.Index} (c : Programs.grp.Tag i)
    (a : T) (ok : Programs.arg c = a.types (object ToIsabelle.Variant.Ground.Example.same Programs.S Programs.R))
    (j : Programs.grp.Slot i c) :
    a.types (object Vine.same Indexed.Vine.exports.layout Table.exported.layout) =
      field Vine.same Indexed.Vine.exports.layout Table.exported.layout i c j := by
  have e : j = Programs.slot c := Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq j.isLt (Programs.unary i c)))
  rw [e]; lem_show a.types (object ToIsabelle.Variant.Ground.Example.same Programs.S Programs.R) = Programs.arg c
  exact ok.symm

open ToIsabelle.Variant.Ground.Example in
/-- Look up the original sized introduction and regular published
constructor in the HOL links. -/
def constructor {i : plan.header.Index} (c : Programs.grp.Tag i) {x} (pub : Programs.named c x)
    (a : T) (ok : Programs.arg c = a.types (object ToIsabelle.Variant.Ground.Example.same Programs.S Programs.R)) : Rule :=
  Lem.Standard.Variant.Indexed.Ground.binding checked i c pub Indexed.Vine.original specialized Indexed.Vine.exports
    Table.exported Vine.same (fun _ => a) (fieldAt c a ok) .adapter

open Lem.ToIsabelle.Variant.Ground.Example in
/-- No client is assumed to be an imported primitive of the source
translation. The rules are derived from the layouts and libraries. -/
def rules : List Rule :=
  [constructor Programs.leaf Programs.names.1 .bool Programs.leafType,
   constructor Programs.rise Programs.names.2.1 (.prod .bool child) Programs.riseType,
   constructor Programs.load Programs.names.2.2.1 (.prod .bool .bool) Programs.loadType,
   constructor Programs.ret Programs.names.2.2.2 (.list root) Programs.backType,
   Binding.pair ids lib reg .bool .bool, Binding.pair ids lib reg .bool child,
   Binding.nil ids lib reg root, Binding.cons ids lib reg root]

def bud? := checkSaved? ids rules ["Client", "bud"] (.arr .bool root)
def fallen? := checkSaved? ids rules ["Client", "fallen"] root

theorem accepted : bud?.isSome ∧ fallen?.isSome := ⟨by lem_rfl, by lem_rfl⟩

def bud := bud?.get accepted.1
def fallen := fallen?.get accepted.2

/-- The saved destinations are exactly the terms translated from the
original linked definitions. -/
theorem generated : Generated ids rules (.arr .bool root) bud.src.body.erase bud.dst.body.erase ∧
    Generated ids rules root fallen.src.body.erase fallen.dst.body.erase :=
  ⟨checkSaved?_generated ids rules _ _ bud (Option.some_get accepted.1).symm,
   checkSaved?_generated ids rules _ _ fallen (Option.some_get accepted.2).symm⟩

/-- These rules contain no tests or selectors for a guarded match. -/
theorem missing_reader : (checkSaved? ids rules ["Client", "read"] (.arr root .bool)).isSome = false :=
  by lem_rfl

attribute [local irreducible] ids bud fallen

open Lem.Standard.VerifiedTargets.Emitted (Equation)
variable {O : TypeOps} (L : Library O) (K : KernelModel O)
  (std : @FromLem.Standard O tw.types L K.families)

def names := [Table.bud, Table.fallen]
noncomputable def rows := [Table.fallenRow L, Table.budRow L]
def Laws := ∀ u ∈ rows L, (kernelRoom O).Sat (.mk K) u.equation.lower

/-- Backward dependency analysis drops all three target reader clauses. -/
theorem slice : (Equation.slice Table.eq (Cases.steps L K std) names).2 =
    (rows L).map (Client.Row.step std) := by lem_rfl

theorem schedule : Equation.check Table.eq Cases.inputs ((rows L).map (Client.Row.step std)) names :=
  by lem_rfl

theorem declared : (rows L).map Client.Row.ref = names.reverse := by lem_rfl

theorem of_cases (h : Cases.Laws L K) : Laws L K := by
  simp only [Laws, rows, List.forall_mem_cons]
  exact ⟨h _ (.tail _ (.head _)), h _ (.head _), fun _ he => (List.not_mem_nil he).elim⟩

attribute [local irreducible] rows names Cases.inputs
variable (base : ∀ r ∈ Cases.inputs, Table.ok L K r)

include std base in
theorem laws_iff : Laws L K ↔ ∀ r ∈ names, Table.ok L K r := by
  apply Client.declarations_iff (rows := rows L) std (schedule L K std) base
  rw [declared L]
  exact fun _ h => List.mem_reverse.mp h

include std base in
/-- In this model the two defining equations are necessary and
sufficient for the original values at both qualified names. -/
theorem values_iff : Laws L K ↔
    HEq (((Table.link L).globals [] Table.bud).closed (K.restrict (Table.sig L)))
      (((Shape.arr .bool root).types ids.maps).back.symm (sw.runtime _ bud.src.sym Fin.elim0)) ∧
    HEq (((Table.link L).globals [] Table.fallen).closed (K.restrict (Table.sig L)))
      ((root.types ids.maps).back.symm (sw.runtime _ fallen.src.sym Fin.elim0)) := by
  rw [laws_iff L K std base, Client.saved_iff std bud (Cases.lookup Table.bud (.head _)),
    Client.saved_iff std fallen (Cases.lookup Table.fallen (.tail _ (.tail _ (.head _))))]
  simp only [names, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, Table.ok]

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Saved
