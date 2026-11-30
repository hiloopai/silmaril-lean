module

public import Silmaril.Logic.Milawa.Indexed.Defs
import Silmaril.Proofs.Logic.Milawa.Indexed

public section

namespace Silmaril.Milawa

/-- The index agrees with list lookup on every table, including duplicate keys. -/
theorem indexedArity_eq (table : ArityTable) :
    indexedArity (indexArities table) = listArity table := by
  funext name count
  simp [indexedArity, listArity, Proofs.indexArity_lookup]

theorem Appeal.checkIndexed_eq (ctx : Context) : checkIndexed ctx = check ctx := by
  simp [checkIndexed, check, indexedArity_eq]

theorem Appeal.checkListIndexed_eq (ctx : Context) :
    checkListIndexed ctx = checkList ctx := by
  simp [checkListIndexed, checkList, indexedArity_eq]

/-- Every success returns the original complete state and every rejection agrees. -/
theorem Admission.Event.admitIndexed_eq (event : Admission.Event) (state : Admission.State) :
    event.admitIndexed state = event.admit state := by
  unfold Admission.Event.admitIndexed Admission.Event.admit
  rw [show Appeal.checkIndexed = Appeal.check from funext Appeal.checkIndexed_eq,
    show Appeal.checkListIndexed = Appeal.checkList from funext Appeal.checkListIndexed_eq]

/-- Replacing the checker in an ordered fold preserves the whole result from any seed. -/
theorem Admission.Event.replayIndexed_eq (events : List Admission.Event) (seed : Admission.State) :
    events.foldlM (fun state event => event.admitIndexed state) seed =
      events.foldlM (fun state event => event.admit state) seed := by
  simp only [Admission.Event.admitIndexed_eq]

end Silmaril.Milawa
