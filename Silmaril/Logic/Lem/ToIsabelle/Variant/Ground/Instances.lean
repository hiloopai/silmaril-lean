module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Sprout
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Certify the saved constructors and guarded reader at one type assignment -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Sprout
open Core Datatype.Indexed.Ground.Client
open scoped Shallow
set_option maxRecDepth 30000
attribute [local irreducible] before after ids rules

theorem accepted : (tip? [.bool]).isSome ∧ (pick? [.bool]).isSome := ⟨by lem_rfl, by lem_rfl⟩

theorem rejected : (pick? []).isNone ∧ (pick? [.bool, .bool]).isNone ∧ (pick? [.nat]).isNone :=
  ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

def tip := (tip? [.bool]).get accepted.1
def pick := (pick? [.bool]).get accepted.2

attribute [local irreducible] tip pick

/-- Reuse the exact instantiated globals in a linked assertion. -/
def source := (Shallow.namedClaim before.development ["Sprout", "got"] (by lem_rfl)).claim
def target := (Shallow.namedClaim after.development ["Sprout", "got"] (by lem_rfl)).claim
def refs := [tip.binding, pick.binding]
def got? := checkTerms? ids refs .bool source.term.erase target.term.erase

theorem got_generated : Generated ids refs .bool source.term.erase target.term.erase :=
  (got?.get (by lem_rfl)).down

noncomputable def program : Program sw.runtime tw.runtime .empty .bool :=
  Elaborates.program (s := source.term) (t := target.term) got_generated.elaborates

theorem got_iff :
    (translate (Development.assertion target)).holds (expand (Development.runtime tw)) ↔
      (translate (Development.assertion source)).holds (expand (Development.runtime sw)) :=
  client_iff program

open Variant.Indexed.Example.Vine
attribute [local irreducible] d checked

private theorem leafResult {D : TypeModel} {H : Datatype.Header} {G : Datatype.Group H}
    (h : G.Realizes D) (i : H.Index) (a : G.Tag i) (δ : TyEnv H.params)
    (u : (G.layout i a).arity = 1) (e : Val δ (G.args Datatype.Adapter.anchor i a (z u)) = Bool)
    (b x : Bool) :
    let t := h.make Datatype.Adapter.anchor δ i a (one u _ (cast e.symm x))
    (if (if h.test Datatype.Adapter.anchor δ i a t then true else false) then
      cast e (h.select Datatype.Adapter.anchor δ i a t (z u)) else b) = x := by simp

attribute [local irreducible] installedFamily
private abbrev i : installedFamily.schema.header.Index := ⟨0, by decide +kernel⟩
private abbrev c : installedFamily.schema.group.Tag i := ⟨0, by decide +kernel⟩
private theorem h : installedFamily.schema.group.Realizes prep.types := prep.realizes _ (by unfold installedFamily; exact List.getElem_mem _)

theorem got_true : target.run = true := by
  refine Eq.trans ?_ (@leafResult prep.types _ _ h i c (fun _ => ⟨Bool, false⟩) ?_ ?_ false true)
  all_goals lem_rfl

/-- Evaluate the specialized assertion by the allocated Leaf equations
and reflect its truth through the two certified instances. -/
theorem got :
    (translate (Development.assertion source)).holds (expand (Development.runtime sw)) ∧
      (translate (Development.assertion target)).holds (expand (Development.runtime tw)) := by
  have h := (claim_run_iff target).mpr got_true
  exact ⟨got_iff.mp h, h⟩

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Sprout
