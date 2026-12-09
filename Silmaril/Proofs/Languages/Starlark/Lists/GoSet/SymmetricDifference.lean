module

public import Silmaril.Languages.Starlark.Lists.GoSet.SymmetricDifference.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Union.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoSet

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoSet

private theorem candidates_eq {heap : Heap} {receiver : Address} {operand : Value} {out : Except Error (List Value)}
    (ran : SelectsSymmetricDifference heap receiver operand out) : symmetricDifferenceCandidates heap receiver operand = out := by
  cases ran with
  | excluded bad => cases operand <;> first | rfl | exact False.elim (bad _ rfl)
  | operandFault read => simp [symmetricDifferenceCandidates, (Runtime.snapshot_observes_iff ..).mp read, bind, Except.bind]
  | receiverFault right left =>
    simp [symmetricDifferenceCandidates, (Runtime.snapshot_observes_iff ..).mp right,
      (Runtime.snapshot_observes_iff ..).mp left, bind, Except.bind]
  | receiverKeysFault right left checked =>
    simp [symmetricDifferenceCandidates, (Runtime.snapshot_observes_iff ..).mp right, (Runtime.snapshot_observes_iff ..).mp left,
      (Snapshot.codesMembers_iff ..).mp checked, bind, Except.bind]
  | operandKeysFault right left checked denied =>
    simp [symmetricDifferenceCandidates, (Runtime.snapshot_observes_iff ..).mp right, (Runtime.snapshot_observes_iff ..).mp left,
      (Snapshot.codesMembers_iff ..).mp checked, (Snapshot.codesMembers_iff ..).mp denied, bind, Except.bind]
  | selected right left checked denied keptLeft keptRight =>
    have lhs := (keepsAbsent_iff _ checked _).mp keptLeft
    have rhs := (keepsAbsent_iff _ denied _).mp keptRight
    simp [symmetricDifferenceCandidates, (Runtime.snapshot_observes_iff ..).mp right, (Runtime.snapshot_observes_iff ..).mp left,
      (Snapshot.codesMembers_iff ..).mp checked, (Snapshot.codesMembers_iff ..).mp denied, lhs, rhs, bind, Except.bind,
      pure, Except.pure]

private theorem candidates_total (heap : Heap) (receiver : Address) (operand : Value) :
    ∃ out, SelectsSymmetricDifference heap receiver operand out := by
  cases operand with
  | set right =>
    cases qr : Runtime.readCell heap right with
    | error => exact ⟨_, .operandFault ((Runtime.snapshot_observes_iff ..).mpr qr)⟩
    | ok rhs =>
      have readRight := (Runtime.snapshot_observes_iff ..).mpr qr
      cases ql : Runtime.readCell heap receiver with
      | error => exact ⟨_, .receiverFault readRight ((Runtime.snapshot_observes_iff ..).mpr ql)⟩
      | ok lhs =>
        have readLeft := (Runtime.snapshot_observes_iff ..).mpr ql
        cases checked : Snapshot.memberCodes Runtime.inputLimit lhs.1 with
        | error => exact ⟨_, .receiverKeysFault readRight readLeft ((Snapshot.codesMembers_iff ..).mpr checked)⟩
        | ok _ =>
          have valid := (Snapshot.codesMembers_iff ..).mpr checked
          cases excluded : Snapshot.memberCodes Runtime.inputLimit rhs.1 with
          | error => exact ⟨_, .operandKeysFault readRight readLeft valid ((Snapshot.codesMembers_iff ..).mpr excluded)⟩
          | ok _ =>
            have denied := (Snapshot.codesMembers_iff ..).mpr excluded
            exact ⟨_, .selected readRight readLeft valid denied
              ((keepsAbsent_iff _ valid _).mpr rfl) ((keepsAbsent_iff _ denied _).mpr rfl)⟩
  | _ => exact ⟨_, .excluded (by intro _ h; cases h)⟩

theorem selectsSymmetricDifference_bound {heap : Heap} {receiver : Address} {operand : Value} {members : List Value}
    (ran : SelectsSymmetricDifference heap receiver operand (.ok members)) : members.length ≤ 2 * Runtime.inputLimit := by
  cases ran with
  | selected _ _ checked denied keptLeft keptRight =>
    have lhs := Nat.le_trans (keepsAbsent_bound keptLeft) (Snapshot.codesMembers_bound checked)
    have rhs := Nat.le_trans (keepsAbsent_bound keptRight) (Snapshot.codesMembers_bound denied)
    simp only [List.length_append]
    omega

private theorem collection_eq {heap : Heap} {selected : List Value} {rows : Except Error (List Entry)}
    (ran : ScansUnion (2 * Runtime.inputLimit) selected [] rows) :
    (Runtime.collect heap (2 * Runtime.inputLimit) selected empty).map Storage.elements = rows.map (List.map Entry.key) :=
  (collect_keys_iff ..).mp ⟨_, ran, rfl⟩

theorem plansSymmetricDifference_iff (heap : Heap) (receiver : Address) (operand : Value) (out : Except Error (List Value)) :
    PlansSymmetricDifference heap receiver operand out ↔ planSymmetricDifference heap receiver operand = out := by
  constructor
  · intro ran
    cases ran with
    | fault selected => simp [planSymmetricDifference, candidates_eq selected, bind, Except.bind]
    | collectFault selected collected =>
      simp only [planSymmetricDifference, candidates_eq selected, bind, Except.bind]
      rw [collection_eq (heap := heap) collected]
      rfl
    | tooLarge selected collected limit =>
      simp only [planSymmetricDifference, candidates_eq selected, bind, Except.bind]
      rw [collection_eq (heap := heap) collected]
      simp [Except.map, Nat.not_le_of_lt limit]
    | ready selected collected limit =>
      simp only [planSymmetricDifference, candidates_eq selected, bind, Except.bind]
      rw [collection_eq (heap := heap) collected]
      simp [Except.map, limit]
  · intro same
    obtain ⟨error | selected, ran⟩ := candidates_total heap receiver operand
    · have : Except.error error = out := by simpa [planSymmetricDifference, candidates_eq ran, bind, Except.bind] using same
      exact this ▸ PlansSymmetricDifference.fault ran
    · obtain ⟨rows, scanned, projected⟩ := (collect_keys_iff heap (2 * Runtime.inputLimit) selected _).mpr rfl
      simp only [planSymmetricDifference, candidates_eq ran, bind, Except.bind] at same
      rw [← projected] at same
      cases rows with
      | error error =>
        have : Except.error error = out := same
        exact this ▸ PlansSymmetricDifference.collectFault ran scanned
      | ok rows =>
        by_cases limit : rows.length ≤ Runtime.inputLimit
        · have : Except.ok (rows.map Entry.key) = out := by simpa [Except.map, limit] using same
          exact this ▸ PlansSymmetricDifference.ready ran scanned limit
        · have : Except.error .setWorkLimit = out := by simpa [Except.map, limit] using same
          exact this ▸ PlansSymmetricDifference.tooLarge ran scanned (Nat.lt_of_not_ge limit)

theorem symmetricDifferences_iff (state : State) (receiver : Address) (operand : Value) (out : Outcome Value) :
    SymmetricDifferences state receiver operand out ↔ symmetricDifferenceAt receiver operand state = out := by
  constructor
  · intro ran
    cases ran with
    | fault plan | fresh plan => simp [symmetricDifferenceAt, (plansSymmetricDifference_iff ..).mp plan]
  · intro same
    subst out
    cases ran : planSymmetricDifference state.heap receiver operand with
    | error => simpa [symmetricDifferenceAt, ran] using SymmetricDifferences.fault ((plansSymmetricDifference_iff ..).mpr ran)
    | ok => simpa [symmetricDifferenceAt, ran] using SymmetricDifferences.fresh ((plansSymmetricDifference_iff ..).mpr ran)

theorem symmetricDifferenceAt_error_preserves {state final : State} {receiver : Address} {operand : Value} {error : Error}
    (ran : symmetricDifferenceAt receiver operand state = .error error final) : final = state := by
  cases (symmetricDifferences_iff ..).mpr ran
  rfl

theorem symmetricDifferenceAt_fresh_frame {state final : State} {receiver : Address} {operand value : Value}
    (ran : symmetricDifferenceAt receiver operand state = .ok value final) :
    ∃ members, value = .set state.heap.size ∧ members.length ≤ Runtime.inputLimit ∧
      final.heap[state.heap.size]? = some ⟨.set members, false⟩ ∧
      (∀ address, address < state.heap.size → final.heap[address]? = state.heap[address]?) ∧
      final.heap.size = state.heap.size + 1 ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators := by
  cases (symmetricDifferences_iff ..).mpr ran with
  | fresh plan =>
    cases plan with
    | ready _ _ limit =>
      refine ⟨_, rfl, by simpa using limit, Array.getElem?_push_size, ?_, by simp, rfl, rfl, rfl⟩
      intro address prior
      simp [Array.getElem?_push, Nat.ne_of_lt prior, prior]

end Silmaril.Proofs.Languages.Starlark.Lists.GoSet
