module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Allocated
public import Silmaril.Logic.Lem.Standard.Variant.Imports
public import Silmaril.Logic.Lem.Shallow.Whole
public import Silmaril.Logic.Lem.Development.Targets.Instances
import all Silmaril.Logic.Lem.Shallow.Whole

/-! # An annotated nested value and both source signs through the Standard reader -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Link.Scoped
open Core Elaboration Shallow Reconstruction.Whole Reconstruction.Expression.Read.Combined
set_option maxRecDepth 100000

def src := lem_files% ["client.lem" =>
  "type nest 'a = Stop | More of 'a * nest (nest 'a)
   let tip : nest bool = More true (More Stop Stop)
   assert yes : match tip with | More b (More _ _) -> b | _ -> false end
   assert no : match tip with | More b Stop -> b | _ -> false end"]

def target (hol : Bool) := if hol then Surface.Target.hol else .isabelle

def linked (hol : Bool) := src.standard (target hol) (by cases hol <;> lem_rfl)
theorem exactLink (hol : Bool) : Standard.linkSources (target hol) _ = .ok (linked hol) :=
  src.standard_ok _

def claim (hol b : Bool) := Shallow.namedClaim (linked hol).development ["Client", if b then "yes" else "no"]
  (by cases hol <;> cases b <;> lem_rfl)

theorem observed (hol b : Bool) : (claim hol b).claim.run = b := by
  cases hol <;> cases b <;> lem_rfl

attribute [local irreducible] linked

def declaration (hol : Bool) :=
  (Standard.Variant.declaration? (linked hol) ["Client"] ["nest"]).get (by cases hol <;> lem_rfl)

theorem constructors (hol : Bool) :
    ∃ s, s.path = ["Client"] ∧ ∃ a : Adapter.NestedAllocation (linked hol).prepared.groups s (declaration hol).val,
      (Adapter.Assigned.nested a).pub.valid s ∧ Exposes (linked hol).development.world.frame a.original :=
  (declaration hol).property.1.iteration (declaration hol).property.2 (by cases hol <;> decide +kernel)

def certificate (hol : Bool) :=
  (readLinked? (linked hol) 64).get (by cases hol <;> lem_rfl)

theorem source (hol b : Bool) :
    ∃ u ∈ goals (linked hol).development (certificate hol).tree (certificate hol).matches,
      u.claim = (claim hol b).claim.obligation ∧
      (u.Holds (Development.runtime u.claim.origin) (Guarded.goalMeaning u) ↔ b = true) := by
  have mem := (linked hol).development.obligation_mem (List.mem_of_find?_eq_some (claim hol b).found)
  rw [← goals_eq _ (certificate hol).tree (certificate hol).matches] at mem
  obtain ⟨u, hu, eq⟩ := List.mem_map.mp mem
  refine ⟨u, hu, eq, ?_⟩
  have on : (linked hol).development.world.rules.isSome := by rw [(linked hol).development.files.extension.rules_eq]; rfl
  rw [← u.origin_iff _ _ (Guarded.goalRealized u on), ← Development.obligation_origin, eq,
    Development.concrete_iff, observed]

open Development

/-- Entailment in each linked model corridor, including non-entailment
of the second assertion. The stock printers are outside this statement. -/
theorem targets (hol b : Bool) :
    (∀ V, ((Development.hol4 V).I.obj (adapted (linked hol).development)).Entails ∅
      (HOL4.FromLem.Family.sentence V (assertion (claim hol b).claim)) ↔ b = true) ∧
    ((Development.isabelle.I.obj (adapted (linked hol).development)).Entails ∅
      (ToIsabelle.translate (assertion (claim hol b).claim)) ↔ b = true) := by
  obtain ⟨u, _, eq, val⟩ := source hol b
  obtain ⟨h, i⟩ := Guarded.targets (linked hol).development u
  rw [show u.claim.sentence = assertion (claim hol b).claim from congrArg Obligation.sentence eq] at h i
  exact ⟨fun V => (h V).trans val, i.trans val⟩

end Silmaril.Logic.Lem.Datatype.Nested.Link.Scoped
