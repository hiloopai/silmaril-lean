module

public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Defs
public import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Defs
import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoSet

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoSet
open Silmaril.Languages.Starlark.Lists.GoDictionary hiding Error
open Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction

private theorem scalar_entries {heap storage entries}
    (related : Related heap scalarProfile storage entries) (entry : Entry) (present : entry ∈ entries) :
    ∃ value, entry.key = .scalar value ∧ entry.keyCode = [.scalar (ScalarKey.ofValue value)] := by
  have observed := List.mem_map_of_mem (f := some) present
  rw [← related_rows heap scalarProfile storage entries related] at observed
  obtain ⟨row, _, read⟩ := List.mem_map.mp observed
  rcases row with ⟨hash, key, value⟩
  cases key <;> simp [observeRow, scalarProfile] at read
  obtain ⟨_, rfl⟩ := read
  exact ⟨_, rfl, rfl⟩

private theorem elements_eq {heap} {storage : Storage} {entries} (related : Related heap scalarProfile storage.table entries) :
    storage.elements = entries.map Entry.key := by
  have pairs := ordered_key_values heap scalarProfile storage.table entries related
  simpa [Storage.elements, Deletion.Table.keys, List.map_map, Function.comp_def] using
    congrArg (List.map Prod.fst) pairs

private theorem codes_lookup (entries : List Entry) (query : ScalarKey) (fuel : Nat)
    (bounded : entries.length ≤ fuel)
    (valid : ∀ entry ∈ entries,
      ∃ value, entry.key = .scalar value ∧ entry.keyCode = [.scalar (ScalarKey.ofValue value)]) :
    ∃ codes, Snapshot.memberCodes fuel (entries.map Entry.key) = .ok codes ∧
      decide (query ∈ codes) = (findEntry [.scalar query] entries).isSome := by
  induction entries generalizing fuel with
  | nil => exact ⟨[], by simp [Snapshot.memberCodes], rfl⟩
  | cons entry rest ih =>
    cases fuel with
    | zero => simp at bounded
    | succ fuel =>
      obtain ⟨value, scalar, code⟩ := valid entry (by simp)
      obtain ⟨codes, computed, sameResult⟩ := ih fuel (by simpa using bounded)
        (fun row present => valid row (by simp [present]))
      refine ⟨ScalarKey.ofValue value :: codes, ?_, ?_⟩
      · simp [Snapshot.memberCodes, scalar, Runtime.keyCode, computed, bind, Except.bind]
      · by_cases same : ScalarKey.ofValue value = query
        · simp [findEntry, code, same]
        · simpa [findEntry, code, same, Ne.symm same] using sameResult

theorem scalar_snapshot_related (heap : Heap) (storage : Storage) (entries : List Entry)
    (query : ScalarKey) (related : Related heap scalarProfile storage.table entries)
    (bounded : entries.length ≤ Runtime.inputLimit) :
    ∃ codes, Snapshot.memberCodes Runtime.inputLimit storage.elements = .ok codes ∧
      decide (query ∈ codes) = (findEntry [.scalar query] entries).isSome := by
  rw [elements_eq related]
  exact codes_lookup entries query Runtime.inputLimit bounded (scalar_entries related)

/-- Lookup in a bounded published projection of a related scalar table agrees
with its checked physical lookup (without dictionary error suppression). -/
theorem membership_related (heap : Heap) (address : Address) (storage : Storage) (entries : List Entry)
    (value : Silmaril.Languages.Starlark.Value) (frozen : Bool) (related : Related heap scalarProfile storage.table entries)
    (bounded : entries.length ≤ Runtime.inputLimit)
    (cell : heap[address]? = some ⟨.set storage.elements, frozen⟩) :
    ∃ flag, Snapshot.contains heap address (.scalar value) = .ok flag ∧
      (lookupEntry heap scalarProfile storage.table (.scalar value)).map Option.isSome = .ok flag := by
  have phys := lookup_agrees heap scalarProfile storage.table entries (.scalar value) _
    (scalar_coherent heap) related rfl
  obtain ⟨_, computed, sameResult⟩ := scalar_snapshot_related heap storage entries (ScalarKey.ofValue value) related bounded
  have coded := Snapshot.membershipCodes_scalar (heap := heap) ((Snapshot.codesMembers_iff ..).mpr computed)
  refine ⟨(findEntry [.scalar (ScalarKey.ofValue value)] entries).isSome, ?_, ?_⟩
  · simp [Snapshot.contains, Runtime.readCell, cell, Snapshot.membershipKey, Runtime.keyCode,
      coded, bind, Except.bind, Except.map, List.mem_map, sameResult]
  · rw [phys]; rfl

private theorem put_length (entry : Entry) (entries : List Entry) :
    (putEntry entry entries).length ≤ entries.length + 1 := by
  induction entries with
  | nil => simp [putEntry]
  | cons old rest ih =>
    simp only [putEntry]
    split <;> simp only [List.length_cons] <;> omega

private theorem collect_related {heap fuel values storage next entries}
    (related : Related heap scalarProfile storage.table entries)
    (ran : Runtime.collect heap fuel values storage = .ok next) :
    ∃ rows, Related heap scalarProfile next.table rows ∧ rows.length ≤ entries.length + fuel := by
  induction fuel generalizing storage values entries with
  | zero =>
    cases values with
    | nil => cases ran; exact ⟨_, related, by simp⟩
    | cons => cases ran
  | succ fuel ih =>
    cases values with
    | nil => cases ran; exact ⟨_, related, by omega⟩
    | cons key tail =>
      cases key with
      | scalar value =>
        have obs := set_agrees heap scalarProfile storage.table entries (.scalar value) (.scalar .none) _
          (scalar_coherent heap) related rfl
        obtain ⟨table, inserted, related'⟩ := obs
        have rest : Runtime.collect heap fuel tail ⟨table⟩ = .ok next := by
          simpa [Runtime.collect, Runtime.checkKey, GoSet.insert, inserted, bind, Except.bind, Except.map,
            Except.mapError] using ran
        obtain ⟨rows, good, limit⟩ := ih related' rest
        refine ⟨rows, good, ?_⟩
        have step := put_length ⟨.scalar value, [.scalar (ScalarKey.ofValue value)], .scalar .none⟩ entries
        exact Nat.le_trans limit (by simpa [Nat.add_assoc, Nat.add_comm 1 fuel] using Nat.add_le_add_right step fuel)
      | _ => cases ran

/-- A successful constructor collection always yields a related table with at
most its input fuel many live representatives. -/
theorem collected_related (heap : Heap) (fuel : Nat) (values : List Value) (storage : Storage)
    (ran : Runtime.collect heap fuel values empty = .ok storage) :
    ∃ entries, Related heap scalarProfile storage.table entries ∧ entries.length ≤ fuel := by
  obtain ⟨entries, related, limit⟩ := collect_related (empty_related heap scalarProfile) ran
  exact ⟨entries, related, by simpa using limit⟩

end Silmaril.Proofs.Languages.Starlark.Lists.GoSet
