module

public import Silmaril.Languages.Starlark.Lists.GoSet.Union.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Thms
import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoSet

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoSet
open GoDictionary.Abstraction

theorem put_union_keys (entry : Entry) (entries : List Entry) :
    (putEntry entry entries).map Entry.key =
      if (findEntry entry.keyCode entries).isSome then entries.map Entry.key
      else entries.map Entry.key ++ [entry.key] := by
  induction entries with
  | nil => simp [putEntry, findEntry]
  | cons old rest ih =>
    by_cases same : old.keyCode == entry.keyCode
    · simp [putEntry, findEntry, same]
    · simp [putEntry, findEntry, same, ih]
      split <;> rfl

theorem scansUnion_input_bound {fuel : Nat} {values : List Value} {initial entries : List Entry}
    (ran : ScansUnion fuel values initial (.ok entries)) : values.length ≤ fuel := by
  generalize outEq : Except.ok entries = out at ran
  induction ran with
  | done => simp
  | work | badKey => cases outEq
  | scalar _ ih => simpa using Nat.succ_le_succ (ih outEq)

theorem scansUnion_output_bound {fuel : Nat} {values : List Value} {initial entries : List Entry}
    (ran : ScansUnion fuel values initial (.ok entries)) : entries.length ≤ initial.length + values.length := by
  generalize outEq : Except.ok entries = out at ran
  induction ran with
  | done => cases outEq; simp
  | work | badKey => cases outEq
  | @scalar _ _ key initial _ _ ih =>
    have bound := ih outEq
    have step := congrArg List.length (put_union_keys ⟨.scalar key, [.scalar (ScalarKey.ofValue key)], .scalar .none⟩ initial)
    simp only [List.length_map] at step
    split at step <;> simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at * <;> omega

private theorem scan_total (fuel : Nat) (members : List Value) (entries : List Entry) :
    ∃ out, ScansUnion fuel members entries out := by
  induction fuel generalizing members entries with
  | zero => cases members <;> exact ⟨_, by first | exact .done | exact .work⟩
  | succ fuel ih =>
    cases members with
    | nil => exact ⟨_, .done⟩
    | cons key rest =>
      cases key with
      | scalar key => obtain ⟨_, ran⟩ := ih rest _; exact ⟨_, .scalar ran⟩
      | _ =>
        first
        | exact ⟨_, .badKey (.unhashable .list)⟩
        | exact ⟨_, .badKey (.unhashable .dict)⟩
        | exact ⟨_, .badKey (.unhashable .set)⟩
        | exact ⟨_, .badKey (.unhashable .range)⟩
        | exact ⟨_, .badKey (.excluded (by intro _ h; cases h) (by intro h; cases h))⟩

private theorem keyFault_eq {key : Value} {error : Error} (checked : Runtime.ChecksKey key (.error error)) :
    Runtime.checkKey key = .error error := by
  cases checked with
  | unhashable h => cases h <;> rfl
  | excluded nonscalar hashable =>
    cases key <;> first | rfl | exact False.elim (nonscalar _ rfl) | exact False.elim (hashable (by constructor))

/-- Exact comparison at the detached-storage boundary. -/
private def ResultRelated (heap : Heap) : Except Error (List Entry) → Except Error Storage → Prop
  | .error error, .error actual => actual = error
  | .ok entries, .ok table => Related heap scalarProfile table.table entries
  | _, _ => False

private theorem scan_agrees {heap : Heap} {storage : Storage} {fuel : Nat} {members : List Value}
    {entries : List Entry} {out : Except Error (List Entry)} (ran : ScansUnion fuel members entries out)
    (related : Related heap scalarProfile storage.table entries) :
    ResultRelated heap out (Runtime.collect heap fuel members storage) := by
  induction ran generalizing storage with
  | done => simpa [Runtime.collect, ResultRelated] using related
  | work => rfl
  | badKey bad =>
    simp only [Runtime.collect, keyFault_eq bad, bind, Except.bind, ResultRelated]
  | @scalar fuel rest key entries out ran ih =>
    obtain ⟨next, inserted, related'⟩ := set_agrees heap scalarProfile storage.table entries (.scalar key)
      (.scalar .none) _ (scalar_coherent heap) related rfl
    simpa [Runtime.collect, Runtime.checkKey, GoSet.insert, inserted, bind, Except.bind, Except.map, Except.mapError]
      using ih (storage := ⟨next⟩) related'

private theorem snapshot_total (heap : Heap) (address : Address) (entries : List Entry) :
    ∃ out, ScansSnapshot heap address entries out := by
  cases h : Runtime.readCell heap address with
  | error => exact ⟨_, .typedFault ((Runtime.observes_iff ..).mpr h)⟩
  | ok pair =>
    obtain ⟨_, ran⟩ := scan_total Runtime.inputLimit pair.1 entries
    exact ⟨_, .scanned ((Runtime.observes_iff ..).mpr h) ran⟩

private theorem snapshot_agrees {heap : Heap} {address : Address} {storage : Storage} {entries : List Entry}
    {out : Except Error (List Entry)} (ran : ScansSnapshot heap address entries out)
    (related : Related heap scalarProfile storage.table entries) :
    ResultRelated heap out (collectSnapshot heap address storage) := by
  cases ran with
  | typedFault read => simp [collectSnapshot, (Runtime.observes_iff ..).mp read, bind, Except.bind, ResultRelated]
  | scanned read scan =>
    simpa [collectSnapshot, (Runtime.observes_iff ..).mp read, bind, Except.bind] using scan_agrees scan related

private theorem extend_total (heap : Heap) (operand : Option Value) (entries : List Entry) :
    ∃ out, ExtendsUnion heap entries operand out := by
  cases operand with
  | none => exact ⟨_, .omitted⟩
  | some value =>
    cases value with
    | set address => obtain ⟨_, ran⟩ := snapshot_total heap address entries; exact ⟨_, .exact ran⟩
    | _ => exact ⟨_, .excluded (by intro _ h; cases h)⟩

private theorem extend_agrees {heap : Heap} {operand : Option Value} {storage : Storage} {entries : List Entry}
    {out : Except Error (List Entry)} (ran : ExtendsUnion heap entries operand out)
    (related : Related heap scalarProfile storage.table entries) :
    ResultRelated heap out (extendUnion heap operand storage) := by
  cases ran with
  | omitted => exact related
  | exact ran => exact snapshot_agrees ran related
  | @excluded value bad => cases value <;> first | rfl | exact False.elim (bad _ rfl)

private theorem result_error {heap : Heap} {error : Error} {result : Except Error Storage}
    (related : ResultRelated heap (.error error) result) : result = .error error := by
  cases result with
  | error => exact congrArg Except.error related
  | ok => exact False.elim related

private theorem result_ok {heap : Heap} {entries : List Entry} {result : Except Error Storage}
    (related : ResultRelated heap (.ok entries) result) :
    ∃ storage, result = .ok storage ∧ Related heap scalarProfile storage.table entries := by
  cases result with
  | error => exact False.elim related
  | ok storage => exact ⟨storage, rfl, related⟩

private theorem elements_eq {heap : Heap} {storage : Storage} {entries : List Entry}
    (related : Related heap scalarProfile storage.table entries) : storage.elements = entries.map Entry.key := by
  simpa [Storage.elements, GoDictionary.Deletion.Table.keys, List.map_map, Function.comp_def] using
    congrArg (List.map Prod.fst) (ordered_key_values heap scalarProfile storage.table entries related)

private theorem collect_keys_eq (heap : Heap) {fuel : Nat} {values : List Value} {entries : Except Error (List Entry)}
    (ran : ScansUnion fuel values [] entries) :
    (Runtime.collect heap fuel values empty).map Storage.elements = entries.map (List.map Entry.key) := by
  have related := scan_agrees (storage := empty) ran (empty_related heap scalarProfile)
  cases entries with
  | error => rw [result_error related]; rfl
  | ok =>
    obtain ⟨_, computed, good⟩ := result_ok related
    rw [computed]
    exact congrArg Except.ok (elements_eq good)

theorem collect_keys_iff (heap : Heap) (fuel : Nat) (values : List Value) (out : Except Error (List Value)) :
    (∃ entries, ScansUnion fuel values [] entries ∧ entries.map (List.map Entry.key) = out) ↔
      (Runtime.collect heap fuel values empty).map Storage.elements = out := by
  constructor
  · rintro ⟨_, ran, rfl⟩
    exact collect_keys_eq heap ran
  · intro same
    obtain ⟨_, ran⟩ := scan_total fuel values []
    exact ⟨_, ran, (collect_keys_eq heap ran).symm.trans same⟩

private theorem plans_total (heap : Heap) (receiver : Address) (operand : Option Value) :
    ∃ out, PlansUnion heap receiver operand out := by
  obtain ⟨_ | left, ran⟩ := snapshot_total heap receiver []
  · exact ⟨_, .leftFault ran⟩
  obtain ⟨_ | merged, mergedRan⟩ := extend_total heap operand left
  · exact ⟨_, .rightFault ran mergedRan⟩
  by_cases h : merged.length ≤ Runtime.inputLimit
  · exact ⟨_, .ready ran mergedRan h⟩
  · exact ⟨_, .tooLarge ran mergedRan (Nat.lt_of_not_ge h)⟩

private theorem plans_eq {heap : Heap} {receiver : Address} {operand : Option Value} {out : Except Error (List Value)}
    (ran : PlansUnion heap receiver operand out) : planUnion heap receiver operand = out := by
  have initial : Related heap scalarProfile empty.table [] := empty_related heap scalarProfile
  cases ran with
  | leftFault left => simp [planUnion, result_error (snapshot_agrees left initial), bind, Except.bind]
  | rightFault left right =>
    obtain ⟨_, h, related⟩ := result_ok (snapshot_agrees left initial)
    simp [planUnion, h, result_error (extend_agrees right related), bind, Except.bind]
  | tooLarge left right limit =>
    obtain ⟨_, h, related⟩ := result_ok (snapshot_agrees left initial)
    obtain ⟨_, h', related'⟩ := result_ok (extend_agrees right related)
    simp [planUnion, h, h', elements_eq related', bind, Except.bind, Nat.not_le_of_lt limit]
  | ready left right limit =>
    obtain ⟨_, h, related⟩ := result_ok (snapshot_agrees left initial)
    obtain ⟨_, h', related'⟩ := result_ok (extend_agrees right related)
    simp [planUnion, h, h', elements_eq related', bind, Except.bind, limit]

theorem plansUnion_iff (heap : Heap) (receiver : Address) (operand : Option Value) (out : Except Error (List Value)) :
    PlansUnion heap receiver operand out ↔ planUnion heap receiver operand = out := by
  refine ⟨plans_eq, fun same => ?_⟩
  obtain ⟨actual, ran⟩ := plans_total heap receiver operand
  rw [← same, plans_eq ran]
  exact ran

theorem unions_iff (state : State) (receiver : Address) (operand : Option Value) (out : Outcome Value) :
    Unions state receiver operand out ↔ unionAt receiver operand state = out := by
  constructor
  · intro ran
    cases ran with
    | fault plan | fresh plan => simp [unionAt, plans_eq plan]
  · intro equal
    subst out
    cases ran : planUnion state.heap receiver operand with
    | error => simpa [unionAt, ran] using Unions.fault ((plansUnion_iff ..).mpr ran)
    | ok => simpa [unionAt, ran] using Unions.fresh ((plansUnion_iff ..).mpr ran)

theorem unionAt_error_preserves {state final : State} {receiver : Address} {operand : Option Value} {error : Error}
    (ran : unionAt receiver operand state = .error error final) : final = state := by
  cases (unions_iff ..).mpr ran
  rfl

theorem unionAt_fresh_frame {state final : State} {receiver : Address} {operand : Option Value} {value : Value}
    (ran : unionAt receiver operand state = .ok value final) :
    ∃ members, value = .set state.heap.size ∧ members.length ≤ Runtime.inputLimit ∧
      final.heap[state.heap.size]? = some ⟨.set members, false⟩ ∧
      (∀ address, address < state.heap.size → final.heap[address]? = state.heap[address]?) ∧
      final.heap.size = state.heap.size + 1 ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators := by
  cases (unions_iff ..).mpr ran with
  | fresh plan =>
    cases plan with
    | ready _ _ limit =>
      refine ⟨_, rfl, by simpa using limit, Array.getElem?_push_size, ?_, by simp, rfl, rfl, rfl⟩
      intro address prior
      simp [Array.getElem?_push, Nat.ne_of_lt prior, prior]

end Silmaril.Proofs.Languages.Starlark.Lists.GoSet
