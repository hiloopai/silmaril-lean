module

public import Silmaril.Languages.Starlark.Lists.GoSet.Intersection.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Union.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoSet

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoSet

private theorem hits_eq {receiver : List ScalarKey} {fuel : Nat} {keys : List Value} {out : Except Error (List Value)}
    (ran : SelectsHits receiver fuel keys out) : selectHits receiver fuel keys = out := by
  induction ran with
  | done => simp [selectHits]
  | work => rfl
  | keyFault checked => simp [selectHits, (Snapshot.codesKey_iff ..).mp checked, bind, Except.bind]
  | tailFault checked _ ih => simp [selectHits, (Snapshot.codesKey_iff ..).mp checked, ih, bind, Except.bind]
  | hit checked member _ ih => simp [selectHits, (Snapshot.codesKey_iff ..).mp checked, ih, member, bind, Except.bind, pure, Except.pure]
  | miss checked absent _ ih => simp [selectHits, (Snapshot.codesKey_iff ..).mp checked, ih, absent, bind, Except.bind, pure, Except.pure]

private theorem hits_total (receiver : List ScalarKey) (fuel : Nat) (keys : List Value) :
    ∃ out, SelectsHits receiver fuel keys out := by
  induction fuel generalizing keys with
  | zero => cases keys <;> exact ⟨_, by first | exact .done | exact .work⟩
  | succ fuel ih =>
    cases keys with
    | nil => exact ⟨_, .done⟩
    | cons key rest =>
      cases checked : Runtime.keyCode key with
      | error => exact ⟨_, .keyFault ((Snapshot.codesKey_iff ..).mpr checked)⟩
      | ok code =>
        have valid := (Snapshot.codesKey_iff ..).mpr checked
        obtain ⟨_ | _, tail⟩ := ih rest
        · exact ⟨_, .tailFault valid tail⟩
        by_cases h : code ∈ receiver
        · exact ⟨_, .hit valid h tail⟩
        · exact ⟨_, .miss valid h tail⟩

theorem selectsHits_iff (receiver : List ScalarKey) (fuel : Nat) (keys : List Value) (out : Except Error (List Value)) :
    SelectsHits receiver fuel keys out ↔ selectHits receiver fuel keys = out := by
  refine ⟨hits_eq, fun same => ?_⟩
  obtain ⟨_, ran⟩ := hits_total receiver fuel keys
  rw [← same, hits_eq ran]
  exact ran

theorem selectsHits_bound {receiver : List ScalarKey} {fuel : Nat} {keys hits : List Value}
    (ran : SelectsHits receiver fuel keys (.ok hits)) : hits.length ≤ keys.length ∧ keys.length ≤ fuel := by
  generalize outEq : Except.ok hits = out at ran
  induction ran generalizing hits with
  | done => cases outEq; simp
  | work | keyFault | tailFault => cases outEq
  | hit _ _ _ ih => cases outEq; obtain ⟨_, _⟩ := ih rfl; simp only [List.length_cons]; omega
  | miss _ _ _ ih => obtain ⟨_, _⟩ := ih outEq; simp only [List.length_cons]; omega

private theorem candidates_eq {heap : Heap} {receiver : Address} {operand : Value} {out : Except Error (List Value)}
    (ran : SelectsIntersection heap receiver operand out) : intersectionCandidates heap receiver operand = out := by
  cases ran with
  | excluded bad => cases operand <;> first | rfl | exact False.elim (bad _ rfl)
  | operandFault read => simp [intersectionCandidates, (Runtime.snapshot_observes_iff ..).mp read, bind, Except.bind]
  | receiverFault right left =>
    simp [intersectionCandidates, (Runtime.snapshot_observes_iff ..).mp right,
      (Runtime.snapshot_observes_iff ..).mp left, bind, Except.bind]
  | snapshotFault right left checked =>
    simp [intersectionCandidates, (Runtime.snapshot_observes_iff ..).mp right, (Runtime.snapshot_observes_iff ..).mp left,
      (Snapshot.codesMembers_iff ..).mp checked, bind, Except.bind]
  | selected right left checked hit =>
    simp [intersectionCandidates, (Runtime.snapshot_observes_iff ..).mp right, (Runtime.snapshot_observes_iff ..).mp left,
      (Snapshot.codesMembers_iff ..).mp checked, bind, Except.bind, hits_eq hit]

private theorem candidates_total (heap : Heap) (receiver : Address) (operand : Value) :
    ∃ out, SelectsIntersection heap receiver operand out := by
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
        | error => exact ⟨_, .snapshotFault readRight readLeft ((Snapshot.codesMembers_iff ..).mpr checked)⟩
        | ok codes =>
          obtain ⟨_, ran⟩ := hits_total codes Runtime.inputLimit rhs.1
          exact ⟨_, .selected readRight readLeft ((Snapshot.codesMembers_iff ..).mpr checked) ran⟩
  | _ => exact ⟨_, .excluded (by intro _ h; cases h)⟩

theorem plansIntersection_iff (heap : Heap) (receiver : Address) (operand : Value) (out : Except Error (List Value)) :
    PlansIntersection heap receiver operand out ↔ planIntersection heap receiver operand = out := by
  constructor
  · intro ran
    cases ran with
    | fault selected => simp [planIntersection, candidates_eq selected, bind, Except.bind]
    | collect selected scanned =>
      simp only [planIntersection, candidates_eq selected, bind, Except.bind]
      exact (collect_keys_iff ..).mp ⟨_, scanned, rfl⟩
  · intro same
    obtain ⟨error | hits, ran⟩ := candidates_total heap receiver operand
    · have fault := PlansIntersection.fault ran
      have : Except.error error = out := by simpa [planIntersection, candidates_eq ran, bind, Except.bind] using same
      exact this ▸ fault
    · have collect := (collect_keys_iff heap Runtime.inputLimit hits out).mpr
        (by simpa [planIntersection, candidates_eq ran, bind, Except.bind] using same)
      obtain ⟨_, scanned, projected⟩ := collect
      exact projected ▸ PlansIntersection.collect ran scanned

private theorem members_bound {heap : Heap} {receiver : Address} {operand : Value} {members : List Value}
    (ran : PlansIntersection heap receiver operand (.ok members)) : members.length ≤ Runtime.inputLimit := by
  generalize outEq : Except.ok members = out at ran
  cases ran with
  | fault => cases outEq
  | @collect hits rows selected scanned =>
    cases rows with
    | error => cases outEq
    | ok entries =>
      cases outEq
      have entriesBound := scansUnion_output_bound scanned
      cases selected with
      | selected _ _ _ valid =>
        obtain ⟨hitBound, keyBound⟩ := selectsHits_bound valid
        simp only [List.length_map, List.length_nil, Nat.zero_add] at *
        exact Nat.le_trans entriesBound (Nat.le_trans hitBound keyBound)

theorem intersections_iff (state : State) (receiver : Address) (operand : Value) (out : Outcome Value) :
    Intersections state receiver operand out ↔ intersectionAt receiver operand state = out := by
  constructor
  · intro ran
    cases ran with
    | fault plan | fresh plan => simp [intersectionAt, (plansIntersection_iff ..).mp plan]
  · intro same
    subst out
    cases ran : planIntersection state.heap receiver operand with
    | error => simpa [intersectionAt, ran] using Intersections.fault ((plansIntersection_iff ..).mpr ran)
    | ok => simpa [intersectionAt, ran] using Intersections.fresh ((plansIntersection_iff ..).mpr ran)

theorem intersectionAt_error_preserves {state final : State} {receiver : Address} {operand : Value} {error : Error}
    (ran : intersectionAt receiver operand state = .error error final) : final = state := by
  cases (intersections_iff ..).mpr ran
  rfl

theorem intersectionAt_fresh_frame {state final : State} {receiver : Address} {operand value : Value}
    (ran : intersectionAt receiver operand state = .ok value final) :
    ∃ members, value = .set state.heap.size ∧ members.length ≤ Runtime.inputLimit ∧
      final.heap[state.heap.size]? = some ⟨.set members, false⟩ ∧
      (∀ address, address < state.heap.size → final.heap[address]? = state.heap[address]?) ∧
      final.heap.size = state.heap.size + 1 ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators := by
  cases (intersections_iff ..).mpr ran with
  | fresh plan =>
    refine ⟨_, rfl, members_bound plan, Array.getElem?_push_size, ?_, by simp, rfl, rfl, rfl⟩
    intro address prior
    simp [Array.getElem?_push, Nat.ne_of_lt prior, prior]

end Silmaril.Proofs.Languages.Starlark.Lists.GoSet
