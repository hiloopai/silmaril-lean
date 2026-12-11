module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry.Source
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Isabelle
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Modify

/-! # The curry dependency with native HOL.eq and shared interpretations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry

open Core ToIsabelle.Basic
open scoped Shallow

noncomputable section

attribute [local irreducible] project

-- Explicit modifiers on equality and operations keep the code generator
-- from unfolding the linked world to infer noncomputability.
noncomputable def equality := (equalityAt? (project true) (table true) bits).get (by lem_rfl)

theorem wrong_name {ss} (d : Linked .isabelle ss) (I : ImportsTable d.development.world.frag) :
    (equalityAt? d { I with name := fun _ => ["Other", "eq"] } bits).isNone := by
  cases equalityAt? d { I with name := fun _ => ["Other", "eq"] } bits with
  | none => rfl
  | some e => exact absurd e.property.2.2 (by change ["Other", "eq"] ≠ ["HOL", "eq"]; decide)

abbrev binding {A} (x : Term (world true).frag Fin.elim0 A) :=
  Inline.binding (world true).symbolEq equality.val bits x

theorem library_slots : (binding (curryCert true).term).refs = [pairRef true] := by lem_rfl
theorem client_slots : (binding (testCert true).term).refs = [curryRef true, pairRef true] := by lem_rfl
theorem claim_slots : (binding (claimCert true).term).refs = [testRef true] := by lem_rfl

theorem library_lookup :
    (table true).find (((curryFields true).take 4).drop 2) (curryRef true).type = some (curryRef true) := by lem_rfl

theorem client_lookup :
    (table true).find (((testFields true).take 4).drop 2) (testRef true).type = some (testRef true) := by lem_rfl

/-- Only the three remaining schemes matter. Interpret them by pairing,
currying and a Boolean truth function. HOL.eq has no user slot. -/
noncomputable def operations : @Model (world true).types (world true).frag :=
  letI := (world true).types
  fun s _ =>
    if h : s = HOL4.FromLem.Basic.Lowering.pairScheme then h.symm ▸ (fun _ a b => (a,b))
    else if h : s = scheme then h.symm ▸ (fun _ f a b => f (a,b))
    else if h : s = binary then h.symm ▸ (fun _ a b => a && !b)
    else fun δ => (s.body.denote δ).point

def agrees (K : @Model (world true).types (world true).frag) (r : Ref (world true).frag 0) : Prop :=
  slotAgrees (world true) K r

theorem tuple_model : agrees operations (pairRef true) := by unfold agrees; lem_rfl
theorem library_model : agrees operations (curryRef true) := by unfold agrees; lem_rfl

private theorem bools (a b : Bool) : (a && !b) = (test true).apply Fin.elim0 a b := by
  apply Bool.eq_iff_iff.mpr
  refine Iff.trans ?_ (matches_iff true a b).symm
  cases a <;> cases b <;> decide

theorem client_model : agrees operations (testRef true) := by
  lem_show (fun a b : Bool => a && !b) = (test true).apply Fin.elim0
  exact funext fun a => funext fun b => bools a b

attribute [local irreducible] equality curryCert testCert claimCert

variable (K : @Model (world true).types (world true).frag)

def libraryLaw := (curryCert true).inlineEquation equality ((binding (curryCert true).term).representation K Fin.elim0)
def clientLaw := (testCert true).inlineEquation equality ((binding (testCert true).term).representation K Fin.elim0)

theorem library_slot_iff (pair : agrees K (pairRef true)) : libraryLaw K ↔ agrees K (curryRef true) := by
  have slots : ∀ r ∈ (binding (curryCert true).term).refs, agrees K r :=
    library_slots.symm ▸ List.forall_mem_singleton.mpr pair
  have h := (curryCert true).inline_local_iff (Development.adaptedModel (build true)).property equality
    ((binding (curryCert true).term).representation K Fin.elim0) slots
  exact h.trans (and_iff_right library_lookup)

theorem client_slot_iff (pair : agrees K (pairRef true)) (lib : libraryLaw K) :
    clientLaw K ↔ agrees K (testRef true) := by
  have slots : ∀ r ∈ (binding (testCert true).term).refs, agrees K r := client_slots.symm ▸
    List.forall_mem_cons.mpr ⟨(library_slot_iff K pair).mp lib, List.forall_mem_singleton.mpr pair⟩
  have h := (testCert true).inline_local_iff (Development.adaptedModel (build true)).property equality
    ((binding (testCert true).term).representation K Fin.elim0) slots
  exact h.trans (and_iff_right client_lookup)

theorem isabelle_model : libraryLaw operations ∧ clientLaw operations := by
  have lib := (library_slot_iff operations tuple_model).mpr library_model
  exact ⟨lib, (client_slot_iff operations tuple_model lib).mpr client_model⟩

end
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry
