module

public import Silmaril.Languages.Starlark.Lists.GoSet.Update.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Union.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Thms

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet.Proofs

theorem finishesUpdate_iff (members suffix : List Value) (out : Except Error (Option (List Value))) :
    FinishesUpdate members suffix out ↔ finishUpdate members suffix = out := by
  constructor
  · intro ran
    cases ran with
    | unchanged => rfl
    | append bound => simp [finishUpdate, List.length_cons] at bound ⊢; exact bound
    | overflow bound => simp [finishUpdate, List.length_cons] at bound ⊢; exact bound
  · intro eq
    subst out
    cases suffix with
    | nil => exact .unchanged
    | cons first rest =>
      by_cases bound : members.length + (rest.length + 1) ≤ Runtime.inputLimit
      · simpa [finishUpdate, bound] using FinishesUpdate.append (members := members) (first := first) (rest := rest) bound
      · simpa [finishUpdate, bound] using FinishesUpdate.overflow (members := members) (first := first) (rest := rest) (Nat.lt_of_not_ge bound)

private theorem collect_eq {heap : Heap} {candidates : List Value} {rows : Except Error (List Entry)}
    (ran : ScansUnion Runtime.inputLimit candidates [] rows) :
    (Runtime.collect heap Runtime.inputLimit candidates empty).map Storage.elements = rows.map (List.map Entry.key) :=
  (collect_keys_iff ..).mp ⟨rows, ran, rfl⟩

theorem plansUpdate_iff (heap : Heap) (operand members : List Value) (out : Except Error (Option (List Value))) :
    PlansUpdate operand members out ↔ planUpdate heap operand members = out := by
  constructor
  · intro ran
    cases ran with
    | receiverFault left => simp [planUpdate, (Snapshot.codesMembers_iff ..).mp left, bind, Except.bind]
    | operandFault left right =>
      simp [planUpdate, (Snapshot.codesMembers_iff ..).mp left, (Snapshot.codesMembers_iff ..).mp right, bind, Except.bind]
    | collectFault left right selected ran =>
      have collect := collect_eq (heap := heap) ran
      cases col : Runtime.collect heap Runtime.inputLimit _ empty <;> rw [col] at collect
      · cases collect
        simp [planUpdate, (Snapshot.codesMembers_iff ..).mp left, (Snapshot.codesMembers_iff ..).mp right,
          (keepsAbsent_iff _ right _).mp selected, bind, Except.bind, col]
      · cases collect
    | done left right selected ran published =>
      have collect := collect_eq (heap := heap) ran
      cases col : Runtime.collect heap Runtime.inputLimit _ empty <;> rw [col] at collect
      · cases collect
      · have suffix := Except.ok.inj collect
        simp [planUpdate, (Snapshot.codesMembers_iff ..).mp left, (Snapshot.codesMembers_iff ..).mp right,
          (keepsAbsent_iff _ right _).mp selected, bind, Except.bind, col, suffix,
          (finishesUpdate_iff ..).mp published]
  · intro eq
    subst out
    cases left : Snapshot.memberCodes Runtime.inputLimit members with
    | error error =>
      simpa [planUpdate, left, bind, Except.bind] using
        PlansUpdate.receiverFault (operand := operand) ((Snapshot.codesMembers_iff ..).mpr left)
    | ok stored =>
      have lc := (Snapshot.codesMembers_iff ..).mpr left
      cases right : Snapshot.memberCodes Runtime.inputLimit operand with
      | error error =>
        simpa [planUpdate, left, right, bind, Except.bind] using
          PlansUpdate.operandFault lc ((Snapshot.codesMembers_iff ..).mpr right)
      | ok incoming =>
        have rc := (Snapshot.codesMembers_iff ..).mpr right
        let candidates := keepAbsent stored incoming operand
        have picked := (keepsAbsent_iff stored rc candidates).mpr rfl
        obtain ⟨rows, ran, projected⟩ := (collect_keys_iff heap Runtime.inputLimit candidates _).mpr rfl
        cases col : Runtime.collect heap Runtime.inputLimit candidates empty with
        | error error =>
          cases rows with
          | error err =>
            rw [col] at projected
            cases projected
            dsimp [candidates] at col
            simpa [planUpdate, left, right, col, bind, Except.bind] using PlansUpdate.collectFault lc rc picked ran
          | ok rows => rw [col] at projected; cases projected
        | ok result =>
          rw [col] at projected
          cases rows with
          | error err => cases projected
          | ok entries =>
            have suffix := Except.ok.inj projected
            dsimp [candidates] at col
            simpa [planUpdate, left, right, col, ← suffix, bind, Except.bind] using
              PlansUpdate.done lc rc picked ran ((finishesUpdate_iff ..).mpr rfl)

theorem updates_iff (state : State) (receiver : Address) (operand : Option Value) (out : Outcome Value) :
    Updates state receiver operand out ↔ updateAt receiver operand state = out := by
  constructor
  · intro ran
    cases ran with
    | omitted => rfl
    | shape shape => rename_i value; cases value <;> first | rfl | exact (shape _ rfl).elim
    | operandFault read => simp [updateAt, (Runtime.observes_iff ..).mp read]
    | empty read => simp [updateAt, (Runtime.observes_iff ..).mp read]
    | frozenSelf read => simp [updateAt, (Runtime.observes_iff ..).mp read]
    | activeSelf read => simp [updateAt, (Runtime.observes_iff ..).mp read]
    | distinct ne read edit =>
      simpa [updateAt, ne, (Runtime.observes_iff ..).mp read] using
        (Runtime.editsMembers_iff _ _ _ _ (plansUpdate_iff state.heap _) _).mp edit
  · intro eq
    subst out
    cases operand with
    | none => exact .omitted
    | some value =>
      cases value with
      | set right =>
        cases read : Runtime.readCell state.heap right with
        | error error => simpa [updateAt, read] using
            Updates.operandFault (receiver := receiver) ((Runtime.observes_iff ..).mpr read)
        | ok result =>
          obtain ⟨members, frozen⟩ := result
          have seen := (Runtime.observes_iff ..).mpr read
          cases members with
          | nil => simpa [updateAt, read] using Updates.empty (receiver := receiver) seen
          | cons first rest =>
            by_cases same : right = receiver
            · subst right
              cases frozen
              · simpa [updateAt, read] using Updates.activeSelf seen
              · simpa [updateAt, read] using Updates.frozenSelf seen
            · simp only [updateAt, read, ite_eq_right same]
              exact .distinct same seen ((Runtime.editsMembers_iff _ _ _ _ (plansUpdate_iff state.heap _) _).mpr rfl)
      | _ => exact .shape (by intro _ h; cases h)

theorem updateAt_error_preserves {state final : State} {receiver : Address} {operand : Option Value} {error : Error}
    (ran : updateAt receiver operand state = .error error final) : final = state := by
  have step := (updates_iff ..).mpr ran
  cases step with
  | shape | operandFault | frozenSelf | activeSelf => rfl
  | distinct _ _ edit => cases edit <;> rfl

private theorem appended {members suffix next : List Value} (step : FinishesUpdate members suffix (.ok (some next))) :
    suffix ≠ [] ∧ (members ++ suffix).length ≤ Runtime.inputLimit ∧ next = members ++ suffix := by
  cases step with
  | append bound => exact ⟨by simp, by simpa using bound, rfl⟩

theorem updateAt_frame {state final : State} {receiver : Address} {operand : Option Value} {value : Value}
    (ran : updateAt receiver operand state = .ok value final) : value = .scalar .none ∧
      (final = state ∨ ∃ members suffix, suffix ≠ [] ∧ (members ++ suffix).length ≤ Runtime.inputLimit ∧
        state.heap[receiver]? = some ⟨.set members, false⟩ ∧
        final.heap[receiver]? = some ⟨.set (members ++ suffix), false⟩ ∧
        (∀ other, other ≠ receiver → final.heap[other]? = state.heap[other]?) ∧
        final.heap.size = state.heap.size ∧ final.bindings = state.bindings ∧
        final.slots = state.slots ∧ final.iterators = state.iterators) := by
  have step := (updates_iff ..).mpr ran
  cases step with
  | omitted | empty => exact ⟨rfl, .inl rfl⟩
  | distinct _ _ edit =>
    cases edit with
    | unchanged => exact ⟨rfl, .inl rfl⟩
    | replace observed _ plan =>
      cases plan with
      | done _ _ _ _ published =>
        obtain ⟨nonempty, bound, rfl⟩ := appended published
        cases observed with
        | live cell =>
          have inside := (Array.getElem?_eq_some_iff.mp cell).choose
          refine ⟨rfl, .inr ⟨_, _, nonempty, bound, cell,
            Array.getElem?_setIfInBounds_self_of_lt inside, ?_, by simp, rfl, rfl, rfl⟩⟩
          intro other ne
          exact Array.getElem?_setIfInBounds_ne (Ne.symm ne)

end Silmaril.Languages.Starlark.Lists.GoSet.Proofs
