module

public import Silmaril.Languages.Starlark.Lists.GoSet.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoDictionary.Deletion.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoSet

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoDictionary
open Silmaril.Languages.Starlark.Lists.GoSet

private theorem reads_eq {table : Deletion.Table} {chain : List Deletion.Address} {members : List Value}
    (read : ReadsMembers table chain members) : (chain.filterMap table.cells).map Row.key = members := by
  induction read with
  | done => rfl
  | more live _ ih => simp [live, ih]

private theorem reads_chain (table : Deletion.Table) (chain : List Deletion.Address)
    (live : ∀ address ∈ chain, (table.cells address).isSome) :
    ReadsMembers table chain ((chain.filterMap table.cells).map Row.key) := by
  induction chain with
  | nil => exact .done
  | cons address later ih =>
    have head := live address (by simp)
    cases found : table.cells address with
    | none => simp [found] at head
    | some row =>
      simpa [found] using ReadsMembers.more found (ih fun other seen => live other (by simp [seen]))

theorem readsMembers_iff (storage : Storage) (members : List Value) (wf : Deletion.WellFormed storage.table) :
    ReadsMembers storage.table storage.table.order members ↔ storage.elements = members := by
  constructor
  · intro read
    exact reads_eq read
  · intro equal
    exact equal ▸ reads_chain storage.table storage.table.order fun address linked =>
      (wf.linked address).mp linked

theorem inserts_iff {seed : Option TextHash.Seed} (heap : Heap) (storage : Storage) (element : Value)
    (out : Except GoDictionary.Error Storage) (wf : Deletion.WellFormed storage.table) :
    Inserts heap storage element seed out ↔ insert heap storage element seed = out := by
  have failed {error} (found : Deletion.lookupWithHash heap storage.table element seed = .error error) :
      insert heap storage element seed = .error error := by
    simp [Silmaril.Languages.Starlark.Lists.GoSet.insert, Deletion.set, found, Except.map, bind, Except.bind]
  have duplicate {hash hit} (found : Deletion.lookupWithHash heap storage.table element seed = .ok (hash, some hit)) :
      insert heap storage element seed = .ok ⟨storage.table.replace hit (.scalar .none)⟩ := by
    simp [Silmaril.Languages.Starlark.Lists.GoSet.insert, Deletion.set, found, Except.map, bind, Except.bind,
      pure, Except.pure]
  have fresh {hash} (found : Deletion.lookupWithHash heap storage.table element seed = .ok (hash, none))
      (room : storage.table.order.length < storage.table.width.limit) :
      insert heap storage element seed = .ok ⟨storage.table.append ⟨hash, element, .scalar .none⟩⟩ := by
    simp [Silmaril.Languages.Starlark.Lists.GoSet.insert, Deletion.set, found, room, Except.map, bind, Except.bind,
      pure, Except.pure]
  have grow {hash} (found : Deletion.lookupWithHash heap storage.table element seed = .ok (hash, none))
      (full : storage.table.width.limit ≤ storage.table.order.length) :
      insert heap storage element seed = .ok ⟨storage.table.grow.append ⟨hash, element, .scalar .none⟩⟩ := by
    simp [Silmaril.Languages.Starlark.Lists.GoSet.insert, Except.map,
      Deletion.set_grows heap storage.table element (.scalar .none) hash wf full found]
  constructor
  · intro ran
    cases ran with
    | fault found => exact failed found
    | duplicate found => exact duplicate found
    | fresh found room => exact fresh found room
    | grow found full => exact grow found full
  · intro equal
    cases found : Deletion.lookupWithHash heap storage.table element seed with
    | error => exact ((failed found).symm.trans equal) ▸ Inserts.fault found
    | ok hit =>
      rcases hit with ⟨hash, spot⟩
      cases spot with
      | some => exact ((duplicate found).symm.trans equal) ▸ Inserts.duplicate found
      | none =>
        by_cases room : storage.table.order.length < storage.table.width.limit
        · exact ((fresh found room).symm.trans equal) ▸ Inserts.fresh found room
        · have full := Nat.le_of_not_gt room
          exact ((grow found full).symm.trans equal) ▸ Inserts.grow found full

theorem erases_iff {seed : Option TextHash.Seed} (heap : Heap) (storage : Storage) (element : Value)
    (out : Except GoDictionary.Error (Bool × Storage)) :
    Erases heap storage element seed out ↔ erase heap storage element seed = out := by
  constructor
  · intro ran
    cases ran with
    | fault fault => simp [erase, (Deletion.deletes_iff ..).mp fault, Except.map]
    | success deleted => simp [erase, (Deletion.deletes_iff ..).mp deleted, Except.map]
  · intro equal
    cases found : Deletion.delete heap storage.table element seed with
    | error => exact (by simpa [erase, found, Except.map] using equal : .error _ = out) ▸
        Erases.fault ((Deletion.deletes_iff ..).mpr found)
    | ok pair =>
      rcases pair with ⟨old, table⟩
      exact (by simpa [erase, found, Except.map] using equal : .ok (old.isSome, ⟨table⟩) = out) ▸
        Erases.success ((Deletion.deletes_iff ..).mpr found)

theorem insert_missing {seed : Option TextHash.Seed} (heap : Heap) (storage : Storage) (element : Value)
    (hash : UInt32) (wf : Deletion.WellFormed storage.table)
    (miss : Deletion.lookupWithHash heap storage.table element seed = .ok (hash, none)) :
    ∃ next, insert heap storage element seed = .ok next ∧ next.elements = storage.elements ++ [element] := by
  by_cases room : storage.table.order.length < storage.table.width.limit
  · refine ⟨_, (inserts_iff _ _ _ _ wf).mp (.fresh miss room), ?_⟩
    simp [Storage.elements, Deletion.Table.keys, Deletion.append_entries _ _ wf]
  · have ⟨_, same, grown⟩ := Deletion.grow_wellFormed _ wf
    refine ⟨_, (inserts_iff _ _ _ _ wf).mp (.grow miss (Nat.le_of_not_gt room)), ?_⟩
    simp [Storage.elements, Deletion.Table.keys, Deletion.append_entries _ _ grown, same]

theorem insert_duplicate {seed : Option TextHash.Seed} (heap : Heap) (storage : Storage) (element : Value)
    (hash : UInt32) (address : Deletion.Address) (row : Row)
    (hit : Deletion.lookupWithHash heap storage.table element seed = .ok (hash, some (address, row)))
    (live : storage.table.cells address = some row) :
    ∃ next, insert heap storage element seed = .ok next ∧ next.elements = storage.elements := by
  refine ⟨⟨storage.table.replace (address, row) (.scalar .none)⟩, ?_, ?_⟩
  · simp [Silmaril.Languages.Starlark.Lists.GoSet.insert, Deletion.set, hit, Except.map, bind, Except.bind,
      pure, Except.pure]
  · simpa [Storage.elements, Deletion.Table.keys, Function.comp_def] using
      congrArg (List.map (Prod.snd : UInt32 × Value → Value))
        (Deletion.replace_keys storage.table address row (.scalar .none) live)

theorem erase_hit {seed : Option TextHash.Seed} (heap : Heap) (storage : Storage) (element : Value)
    (hash : UInt32) (address : Deletion.Address) (row : Row) (wf : Deletion.WellFormed storage.table)
    (hit : Deletion.lookupWithHash heap storage.table element seed = .ok (hash, some (address, row))) :
    ∃ next, erase heap storage element seed = .ok (true, next) ∧
      next.elements = ((storage.table.order.erase address).filterMap storage.table.cells).map Row.key := by
  refine ⟨⟨storage.table.unlink address⟩, ?_, ?_⟩
  · simp [erase, Deletion.delete, hit, Except.map, bind, Except.bind, pure, Except.pure]
  · exact congrArg (List.map Row.key) (Deletion.unlink_entries storage.table address wf)

end Silmaril.Proofs.Languages.Starlark.Lists.GoSet
