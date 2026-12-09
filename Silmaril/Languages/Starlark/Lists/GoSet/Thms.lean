module

public import Silmaril.Languages.Starlark.Lists.GoSet.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Storage

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

open GoDictionary

/-- In well-formed storage the executable view reads exactly the linked
sequence of original representatives. -/
theorem readsMembers_iff (storage : Storage) (members : List Value) (wf : Deletion.WellFormed storage.table) :
    ReadsMembers storage.table storage.table.order members ↔ storage.elements = members :=
  Proofs.Languages.Starlark.Lists.GoSet.readsMembers_iff storage members wf

theorem inserts_iff {seed : Option TextHash.Seed} (heap : Heap) (storage : Storage) (element : Value)
    (out : Except GoDictionary.Error Storage) (wf : Deletion.WellFormed storage.table) :
    Inserts heap storage element seed out ↔ insert heap storage element seed = out :=
  Proofs.Languages.Starlark.Lists.GoSet.inserts_iff heap storage element out wf

theorem erases_iff {seed : Option TextHash.Seed} (heap : Heap) (storage : Storage) (element : Value)
    (out : Except GoDictionary.Error (Bool × Storage)) :
    Erases heap storage element seed out ↔ erase heap storage element seed = out :=
  Proofs.Languages.Starlark.Lists.GoSet.erases_iff heap storage element out

/-- The detached storage operation preserves the entire caller state on
both success and failure. -/
theorem insertAt_eq_of_inserts {seed : Option TextHash.Seed} {state : State} {storage : Storage}
    {element : Value} {out : Except GoDictionary.Error Storage} (wf : Deletion.WellFormed storage.table)
    (ran : Inserts state.heap storage element seed out) :
    insertAt storage element seed state = (match out with
      | .ok next => .ok next state | .error err => .error err state) := by
  simp only [insertAt, (inserts_iff _ _ _ _ wf).mp ran]
  cases out <;> rfl

theorem eraseAt_eq_of_erases {seed : Option TextHash.Seed} {state : State} {storage : Storage}
    {element : Value} {out : Except GoDictionary.Error (Bool × Storage)} (ran : Erases state.heap storage element seed out) :
    eraseAt storage element seed state = (match out with
      | .ok next => .ok next state | .error err => .error err state) := by
  simp only [eraseAt, (erases_iff ..).mp ran]
  cases out <;> rfl

/-- A new member links at the tail, even if insertion grows the table. -/
theorem insert_missing {seed : Option TextHash.Seed} (heap : Heap) (storage : Storage) (element : Value)
    (hash : UInt32) (wf : Deletion.WellFormed storage.table)
    (miss : Deletion.lookupWithHash heap storage.table element seed = .ok (hash, none)) :
    ∃ next, insert heap storage element seed = .ok next ∧ next.elements = storage.elements ++ [element] :=
  Proofs.Languages.Starlark.Lists.GoSet.insert_missing heap storage element hash wf miss

/-- Reinserting an equal member does not move or replace the stored representative. -/
theorem insert_duplicate {seed : Option TextHash.Seed} (heap : Heap) (storage : Storage) (element : Value)
    (hash : UInt32) (address : Deletion.Address) (row : Row)
    (hit : Deletion.lookupWithHash heap storage.table element seed = .ok (hash, some (address, row)))
    (live : storage.table.cells address = some row) :
    ∃ next, insert heap storage element seed = .ok next ∧ next.elements = storage.elements :=
  Proofs.Languages.Starlark.Lists.GoSet.insert_duplicate heap storage element hash address row hit live

/-- Removing a selected member unlinks just that position, leaving every
other representative in the original order. -/
theorem erase_hit {seed : Option TextHash.Seed} (heap : Heap) (storage : Storage) (element : Value)
    (hash : UInt32) (address : Deletion.Address) (row : Row) (wf : Deletion.WellFormed storage.table)
    (hit : Deletion.lookupWithHash heap storage.table element seed = .ok (hash, some (address, row))) :
    ∃ next, erase heap storage element seed = .ok (true, next) ∧
      next.elements = ((storage.table.order.erase address).filterMap storage.table.cells).map Row.key :=
  Proofs.Languages.Starlark.Lists.GoSet.erase_hit heap storage element hash address row wf hit

end Silmaril.Languages.Starlark.Lists.GoSet
