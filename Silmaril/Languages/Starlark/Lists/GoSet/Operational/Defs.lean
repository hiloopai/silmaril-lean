module

public import Silmaril.Languages.Starlark.Lists.GoSet.Defs
public import Silmaril.Languages.Starlark.Lists.GoDictionary.Deletion.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

open GoDictionary

/-- Read the linked live rows, not the bucket slots, preserving the original
representative in each row. A missing link has no reading. -/
inductive ReadsMembers (table : Deletion.Table) : List Deletion.Address → List Value → Prop where
  | done : ReadsMembers table [] []
  | more {address later row members} : table.cells address = some row →
      ReadsMembers table later members → ReadsMembers table (address :: later) (row.key :: members)

/-- Independent storage rules, using the pinned hash/probe model to select
an existing row. Only a miss can grow the table and link a new member. -/
inductive Inserts (heap : Heap) (storage : Storage) (element : Value) (seed : Option TextHash.Seed) :
    Except GoDictionary.Error Storage → Prop where
  | fault {error} : Deletion.lookupWithHash heap storage.table element seed = .error error →
      Inserts heap storage element seed (.error error)
  | duplicate {hash hit} : Deletion.lookupWithHash heap storage.table element seed = .ok (hash, some hit) →
      Inserts heap storage element seed (.ok ⟨storage.table.replace hit (.scalar .none)⟩)
  | fresh {hash} : Deletion.lookupWithHash heap storage.table element seed = .ok (hash, none) →
      storage.table.order.length < storage.table.width.limit →
      Inserts heap storage element seed (.ok ⟨storage.table.append ⟨hash, element, .scalar .none⟩⟩)
  | grow {hash} : Deletion.lookupWithHash heap storage.table element seed = .ok (hash, none) →
      storage.table.width.limit ≤ storage.table.order.length →
      Inserts heap storage element seed (.ok ⟨storage.table.grow.append ⟨hash, element, .scalar .none⟩⟩)

/-- Erasing projects the hit bit and exact successor from the independent
unlink rules. It makes no decision about how a missing key is reported. -/
inductive Erases (heap : Heap) (storage : Storage) (element : Value) (seed : Option TextHash.Seed) :
    Except GoDictionary.Error (Bool × Storage) → Prop where
  | fault {error} : Deletion.Deletes heap storage.table element seed (.error error) →
      Erases heap storage element seed (.error error)
  | success {old table} : Deletion.Deletes heap storage.table element seed (.ok (old, table)) →
      Erases heap storage element seed (.ok (old.isSome, ⟨table⟩))

end Silmaril.Languages.Starlark.Lists.GoSet
