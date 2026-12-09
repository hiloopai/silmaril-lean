module

public import Silmaril.Languages.Starlark.Lists.GoSet.Add.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Membership.Thms
import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoSet

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoSet

theorem plansAdd_iff (members : List Value) (key : Value) (out : Except Error (Option (List Value))) :
    PlansAdd members key out ↔ planAdd members key = out := by
  have sound {out} (h : PlansAdd members key out) : planAdd members key = out := by
    cases h with
    | keyFault query => simp [planAdd, (Snapshot.codesKey_iff ..).mp query, bind, Except.bind]
    | snapshotFault query stored =>
      simp [planAdd, (Snapshot.codesKey_iff ..).mp query, (Snapshot.codesMembers_iff ..).mp stored, bind, Except.bind]
    | duplicate query stored hit =>
      simp [planAdd, (Snapshot.codesKey_iff ..).mp query, (Snapshot.codesMembers_iff ..).mp stored, bind, Except.bind, hit]
    | full query stored miss limit =>
      simp [planAdd, (Snapshot.codesKey_iff ..).mp query, (Snapshot.codesMembers_iff ..).mp stored, bind, Except.bind, miss, Nat.not_lt.mpr limit]
    | append query stored miss room =>
      simp [planAdd, (Snapshot.codesKey_iff ..).mp query, (Snapshot.codesMembers_iff ..).mp stored, bind, Except.bind, miss, room]
  refine ⟨sound, fun equal => ?_⟩
  suffices ∃ result, PlansAdd members key result by
    obtain ⟨_, ran⟩ := this
    exact ((sound ran).symm.trans equal) ▸ ran
  cases query : Runtime.keyCode key with
  | error => exact ⟨_, .keyFault ((Snapshot.codesKey_iff ..).mpr query)⟩
  | ok code =>
    have query := (Snapshot.codesKey_iff ..).mpr query
    cases stored : Snapshot.memberCodes Runtime.inputLimit members with
    | error => exact ⟨_, .snapshotFault query ((Snapshot.codesMembers_iff ..).mpr stored)⟩
    | ok codes =>
      have stored := (Snapshot.codesMembers_iff ..).mpr stored
      by_cases hit : code ∈ codes
      · exact ⟨_, .duplicate query stored hit⟩
      · by_cases room : members.length < Runtime.inputLimit
        · exact ⟨_, .append query stored hit room⟩
        · exact ⟨_, .full query stored hit (Nat.le_of_not_gt room)⟩

theorem adds_iff (state : State) (address : Address) (key : Value) (out : Outcome Value) :
    Adds state address key out ↔ addAt address key state = out := by
  unfold addAt
  rw [← Runtime.editsMembers_iff state address _ (fun members => PlansAdd members key)
    (fun members result => plansAdd_iff members key result)]
  constructor <;> intro ran <;> cases ran
  · exact .guarded ‹_›
  · exact .fault ‹_› ‹_› ‹_›
  · exact .unchanged ‹_› ‹_› ‹_›
  · exact .replace ‹_› ‹_› ‹_›
  · exact .guarded ‹_›
  · exact .fault ‹_› ‹_› ‹_›
  · exact .duplicate ‹_› ‹_› ‹_›
  · exact .append ‹_› ‹_› ‹_›

theorem addAt_error_preserves {state final : State} {address : Address} {key : Value} {error : Error}
    (ran : addAt address key state = .error error final) : final = state := by
  cases (adds_iff ..).mpr ran <;> rfl

theorem addAt_append_alias {state : State} {address : Address} {key : Value} {members next : List Value}
    (cell : state.heap[address]? = some ⟨.set members, false⟩) (inactive : address ∉ state.iterators)
    (plan : PlansAdd members key (.ok (some next))) :
    ∃ final, addAt address key state = .ok (.scalar .none) final ∧
      next = members ++ [key] ∧ next.length ≤ Runtime.inputLimit ∧
      final.heap[address]? = some ⟨.set next, false⟩ ∧
      (∀ other, other ≠ address → final.heap[other]? = state.heap[other]?) ∧
      final.heap.size = state.heap.size ∧ final.bindings = state.bindings ∧
      final.slots = state.slots ∧ final.iterators = state.iterators := by
  have observed : Runtime.Observes state.heap address (.ok (members, false)) := .live cell
  have ran := (adds_iff ..).mp (.append observed inactive plan)
  have inside := (Array.getElem?_eq_some_iff.mp cell).choose
  cases plan with
  | append query stored miss room =>
    refine ⟨_, ran, rfl, ?_, Array.getElem?_setIfInBounds_self_of_lt inside, ?_, by simp, rfl, rfl, rfl⟩
    · simpa using Nat.succ_le_of_lt room
    · intro other otherNe
      exact Array.getElem?_setIfInBounds_ne (Ne.symm otherNe)

open GoDictionary.Abstraction in
private theorem keys_eq {heap storage entries} (rel : Related heap scalarProfile (Storage.table storage) entries) :
    storage.elements = entries.map Entry.key := by
  have pairs := ordered_key_values heap scalarProfile storage.table entries rel
  simpa [Storage.elements, GoDictionary.Deletion.Table.keys, List.map_map, Function.comp_def] using
    congrArg (List.map Prod.fst) pairs

private theorem put_of_miss (entries : List Entry) (entry : Entry)
    (miss : findEntry entry.keyCode entries = none) : putEntry entry entries = entries ++ [entry] := by
  induction entries with
  | nil => rfl
  | cons first rest ih =>
    by_cases eq : first.keyCode = entry.keyCode
    · simp [findEntry, eq] at miss
    · have tail : findEntry entry.keyCode rest = none := by simpa [findEntry, eq] using miss
      simp [putEntry, eq, ih tail]

open GoDictionary.Abstraction in
theorem planAdd_related (heap : Heap) (address : Address) (storage : Storage) (entries : List Entry)
    (value : Silmaril.Languages.Starlark.Value) (frozen : Bool) (related : Related heap scalarProfile storage.table entries)
    (room : entries.length < Runtime.inputLimit)
    (cell : heap[address]? = some ⟨.set storage.elements, frozen⟩) :
    ∃ hit, lookupEntry heap scalarProfile storage.table (.scalar value) = .ok hit ∧
      (match hit with
      | some _ => planAdd storage.elements (.scalar value) = .ok none
      | none => ∃ next, GoSet.insert heap storage (.scalar value) = .ok next ∧
          planAdd storage.elements (.scalar value) = .ok (some next.elements)) := by
  have looked := lookup_agrees heap scalarProfile storage.table entries (.scalar value) _
    (scalar_coherent heap) related rfl
  obtain ⟨flag, _, same⟩ := membership_related heap address storage entries value frozen related (Nat.le_of_lt room) cell
  obtain ⟨codes, rs, codeHit⟩ := scalar_snapshot_related heap storage entries (ScalarKey.ofValue value) related (Nat.le_of_lt room)
  rw [looked, Except.map] at same
  have check := codeHit.trans (Except.ok.inj same)
  have hasRoom : storage.elements.length < Runtime.inputLimit := by simpa [keys_eq related] using room
  have plan : planAdd storage.elements (.scalar value) = .ok (if flag then none else some (storage.elements ++ [.scalar value])) := by
    by_cases present : ScalarKey.ofValue value ∈ codes <;>
      simp_all [planAdd, Runtime.keyCode, bind, Except.bind]
  refine ⟨_, looked, ?_⟩
  split
  next found hit =>
    rw [hit] at same
    cases same
    exact plan
  next missed =>
    rw [missed] at same
    cases same
    let row : Entry := ⟨.scalar value, [.scalar (ScalarKey.ofValue value)], .scalar .none⟩
    obtain ⟨table, inserted, related'⟩ := set_agrees heap scalarProfile storage.table entries row.key row.value _
      (scalar_coherent heap) related rfl
    refine ⟨⟨table⟩, by simp [GoSet.insert, row, inserted, Except.map], ?_⟩
    rw [plan, keys_eq (storage := ⟨table⟩) related', put_of_miss entries row missed, keys_eq related]
    simp [row]

end Silmaril.Proofs.Languages.Starlark.Lists.GoSet
