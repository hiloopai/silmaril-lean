module

public import Silmaril.Languages.Python.Core.Closure.Call.IntegerKeywords.Defs

@[expose] public section
namespace Silmaril.Proofs.Languages.Python.Core.Closure.Call.IntegerKeywords

open Silmaril.Languages.Python.Core.Closure.Call.IntegerKeywords

private theorem mapSlots {supplied : List (String × Int)} {formals : List (String × Option Int)}
    {values : List Int} (result : formals.mapM (slotValue supplied) = some values) :
    List.Forall₂ (fun slot value => slotValue supplied slot = some value) formals values := by
  induction formals generalizing values with
  | nil =>
    simp at result
    subst values
    exact .nil
  | cons slot tail ih =>
    cases next : slotValue supplied slot with
    | none => simp [List.mapM_cons, next, bind, Option.bind] at result
    | some value =>
      cases remaining : tail.mapM (slotValue supplied) with
      | none => simp [List.mapM_cons, next, remaining, bind, Option.bind] at result
      | some rest =>
        simp [List.mapM_cons, next, remaining, bind, Option.bind, pure] at result
        subst values
        exact .cons next (ih remaining)

private theorem slotCount {formals : List (String × Option Int)} {values : List Int}
    (matched : List.Forall₂ (fun _ _ => True) formals values) : formals.length = values.length := by
  induction matched with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem prepare_sound {names : List String} {defaults : List Int} {actuals : Actuals} {values : List Int}
    (bound : prepare? names defaults actuals = some values) :
    actuals.valid names defaults = true ∧ values.length = names.length ∧
    List.Forall₂ (fun slot value => slotValue (actuals.supplied names) slot = some value)
      (slots names defaults) values := by
  unfold prepare? at bound
  split at bound
  next valid =>
    have matched := mapSlots bound
    have count := slotCount (matched.imp (fun _ _ _ => trivial))
    have fits : defaults.length ≤ names.length := by
      simp [Actuals.valid] at valid
      exact valid.1.1.1.2
    have slotsLength : (slots names defaults).length = names.length := by
      simp [slots, Nat.sub_add_cancel fits]
    exact ⟨valid, count.symm.trans slotsLength, matched⟩
  next => contradiction

end Silmaril.Proofs.Languages.Python.Core.Closure.Call.IntegerKeywords
