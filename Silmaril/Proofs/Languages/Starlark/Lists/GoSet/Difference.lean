module

public import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Union.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoSet

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoSet

private theorem keeps_eq {excluded codes : List ScalarKey} {members survivors : List Value}
    (ran : KeepsAbsent excluded members codes survivors) : keepAbsent excluded codes members = survivors := by
  induction ran with
  | done => rfl
  | drop present _ ih => simpa [keepAbsent, present] using ih
  | @keep value _ _ _ _ absent _ ih => simpa [keepAbsent, absent] using congrArg (List.cons value) ih

private theorem keeps_total (excluded : List ScalarKey) {fuel : Nat} {members : List Value} {codes : List ScalarKey}
    (checked : Snapshot.CodesMembers fuel members (.ok codes)) : ∃ survivors, KeepsAbsent excluded members codes survivors := by
  generalize outEq : Except.ok codes = out at checked
  induction checked generalizing codes with
  | empty => cases outEq; exact ⟨[], .done⟩
  | work | keyFault | tailFault => cases outEq
  | @cons _ _ code _ _ _ _ ih =>
    cases outEq
    obtain ⟨_, ran⟩ := ih rfl
    by_cases found : code ∈ excluded
    · exact ⟨_, .drop found ran⟩
    · exact ⟨_, .keep found ran⟩

theorem keepsAbsent_iff (excluded : List ScalarKey) {fuel : Nat} {members : List Value} {codes : List ScalarKey}
    (checked : Snapshot.CodesMembers fuel members (.ok codes)) (survivors : List Value) :
    KeepsAbsent excluded members codes survivors ↔ keepAbsent excluded codes members = survivors := by
  refine ⟨keeps_eq, fun same => ?_⟩
  obtain ⟨_, ran⟩ := keeps_total excluded checked
  rw [← same, keeps_eq ran]
  exact ran

theorem keepsAbsent_bound {excluded codes : List ScalarKey} {members survivors : List Value}
    (ran : KeepsAbsent excluded members codes survivors) : survivors.length ≤ members.length := by
  induction ran with
  | done => exact Nat.le_refl 0
  | drop _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | keep _ _ ih => exact Nat.succ_le_succ ih

private theorem candidates_eq {heap : Heap} {receiver : Address} {operand : Value} {out : Except Error (List Value)}
    (ran : SelectsDifference heap receiver operand out) : differenceCandidates heap receiver operand = out := by
  cases ran with
  | excluded bad => cases operand <;> first | rfl | exact False.elim (bad _ rfl)
  | operandFault read => simp [differenceCandidates, (Runtime.snapshot_observes_iff ..).mp read, bind, Except.bind]
  | receiverFault right left =>
    simp [differenceCandidates, (Runtime.snapshot_observes_iff ..).mp right,
      (Runtime.snapshot_observes_iff ..).mp left, bind, Except.bind]
  | receiverKeysFault right left checked =>
    simp [differenceCandidates, (Runtime.snapshot_observes_iff ..).mp right, (Runtime.snapshot_observes_iff ..).mp left,
      (Snapshot.codesMembers_iff ..).mp checked, bind, Except.bind]
  | operandKeysFault right left checked denied =>
    simp [differenceCandidates, (Runtime.snapshot_observes_iff ..).mp right, (Runtime.snapshot_observes_iff ..).mp left,
      (Snapshot.codesMembers_iff ..).mp checked, (Snapshot.codesMembers_iff ..).mp denied, bind, Except.bind]
  | selected right left checked denied kept =>
    simp [differenceCandidates, (Runtime.snapshot_observes_iff ..).mp right, (Runtime.snapshot_observes_iff ..).mp left,
      (Snapshot.codesMembers_iff ..).mp checked, (Snapshot.codesMembers_iff ..).mp denied, keeps_eq kept, bind, Except.bind,
      pure, Except.pure]

private theorem candidates_total (heap : Heap) (receiver : Address) (operand : Value) :
    ∃ out, SelectsDifference heap receiver operand out := by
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
          | ok denied =>
            obtain ⟨_, kept⟩ := keeps_total denied valid
            exact ⟨_, .selected readRight readLeft valid ((Snapshot.codesMembers_iff ..).mpr excluded) kept⟩
  | _ => exact ⟨_, .excluded (by intro _ h; cases h)⟩

theorem plansDifference_iff (heap : Heap) (receiver : Address) (operand : Value) (out : Except Error (List Value)) :
    PlansDifference heap receiver operand out ↔ planDifference heap receiver operand = out := by
  constructor
  · intro ran
    cases ran with
    | fault selected => simp [planDifference, candidates_eq selected, bind, Except.bind]
    | collect selected scanned =>
      simp only [planDifference, candidates_eq selected, bind, Except.bind]
      exact (collect_keys_iff ..).mp ⟨_, scanned, rfl⟩
  · intro same
    obtain ⟨error | survivors, ran⟩ := candidates_total heap receiver operand
    · have fault := PlansDifference.fault ran
      have : Except.error error = out := by simpa [planDifference, candidates_eq ran, bind, Except.bind] using same
      exact this ▸ fault
    · have collect := (collect_keys_iff heap Runtime.inputLimit survivors out).mpr
        (by simpa [planDifference, candidates_eq ran, bind, Except.bind] using same)
      obtain ⟨_, scanned, projected⟩ := collect
      exact projected ▸ PlansDifference.collect ran scanned

private theorem members_bound {heap : Heap} {receiver : Address} {operand : Value} {members : List Value}
    (ran : PlansDifference heap receiver operand (.ok members)) : members.length ≤ Runtime.inputLimit := by
  generalize outEq : Except.ok members = out at ran
  cases ran with
  | fault => cases outEq
  | @collect _ rows selected scanned =>
    cases rows with
    | error => cases outEq
    | ok entries =>
      cases outEq
      have entriesBound := scansUnion_output_bound scanned
      cases selected with
      | selected _ _ checked _ kept =>
        simp only [List.length_map, List.length_nil, Nat.zero_add] at *
        exact Nat.le_trans entriesBound (Nat.le_trans (keepsAbsent_bound kept) (Snapshot.codesMembers_bound checked))

theorem differences_iff (state : State) (receiver : Address) (operand : Value) (out : Outcome Value) :
    Differences state receiver operand out ↔ differenceAt receiver operand state = out := by
  constructor
  · intro ran
    cases ran with
    | fault plan | fresh plan => simp [differenceAt, (plansDifference_iff ..).mp plan]
  · intro same
    subst out
    cases ran : planDifference state.heap receiver operand with
    | error => simpa [differenceAt, ran] using Differences.fault ((plansDifference_iff ..).mpr ran)
    | ok => simpa [differenceAt, ran] using Differences.fresh ((plansDifference_iff ..).mpr ran)

theorem differenceAt_error_preserves {state final : State} {receiver : Address} {operand : Value} {error : Error}
    (ran : differenceAt receiver operand state = .error error final) : final = state := by
  cases (differences_iff ..).mpr ran
  rfl

theorem differenceAt_fresh_frame {state final : State} {receiver : Address} {operand value : Value}
    (ran : differenceAt receiver operand state = .ok value final) :
    ∃ members, value = .set state.heap.size ∧ members.length ≤ Runtime.inputLimit ∧
      final.heap[state.heap.size]? = some ⟨.set members, false⟩ ∧
      (∀ address, address < state.heap.size → final.heap[address]? = state.heap[address]?) ∧
      final.heap.size = state.heap.size + 1 ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators := by
  cases (differences_iff ..).mpr ran with
  | fresh plan =>
    refine ⟨_, rfl, members_bound plan, Array.getElem?_push_size, ?_, by simp, rfl, rfl, rfl⟩
    intro address prior
    simp [Array.getElem?_push, Nat.ne_of_lt prior, prior]

end Silmaril.Proofs.Languages.Starlark.Lists.GoSet
