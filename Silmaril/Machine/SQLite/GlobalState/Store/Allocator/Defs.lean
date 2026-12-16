module

public import Silmaril.Machine.Allocation.Defs
public import Silmaril.Machine.SQLite.GlobalState.Store.Defs

@[expose] public section

namespace Silmaril.Machine.SQLite.GlobalState

universe u v p l t

export Silmaril.Machine.Allocation
  (AllocationEntry AllocationEntry.live AllocationEntry.freed AllocationHistory
   AllocationHistory.lookup AllocationHistory.Fresh)

/-- The tag specifies which identity space a combined lookup observes. -/
inductive StoreId (ObjectId : Type u) (AllocId : Type v) where
  | object (id : ObjectId)
  | allocation (id : AllocId)
  deriving DecidableEq, Repr

inductive StoreEntry (Payload : ObjectKind → Type p) (Live : Type l) (Tombstone : Type t) where
  | object (entry : HistoryEntry Payload)
  | allocation (entry : AllocationEntry Live Tombstone)

def StoreEntry.toObject {Payload : ObjectKind → Type p} {Live : Type l} {Tombstone : Type t} :
    StoreEntry Payload Live Tombstone → Option (Object Payload)
  | .object entry => entry.toObject
  | .allocation _ => none

/-- Object presence and allocator history are independent observations. A resource
contract can relate an object to the block that provides its storage. -/
abbrev AllocatorStore (ObjectId : Type u) (AllocId : Type v)
    [BEq ObjectId] [Hashable ObjectId] [BEq AllocId] [Hashable AllocId]
    (Payload : ObjectKind → Type p) (Live : Type l) (Tombstone : Type t) :=
  Allocation.Store (History ObjectId Payload) AllocId Live Tombstone

variable {ObjectId : Type u} [BEq ObjectId] [Hashable ObjectId] [LawfulBEq ObjectId]
variable {AllocId : Type v} [BEq AllocId] [Hashable AllocId] [LawfulBEq AllocId]
variable {Payload : ObjectKind → Type p} {Live : Type l} {Tombstone : Type t}

/-- Tagged lookup in the objects-only snapshot. Allocation IDs are outside its domain. -/
def Objects.lookupTagged (store : Objects ObjectId Payload) :
    StoreId ObjectId AllocId → Option (Object Payload)
  | .object id => store.lookup id
  | .allocation _ => none

namespace AllocatorStore

@[match_pattern] abbrev mk (objectHistory : History ObjectId Payload)
    (allocationHistory : AllocationHistory AllocId Live Tombstone) :
    AllocatorStore ObjectId AllocId Payload Live Tombstone :=
  ⟨objectHistory, allocationHistory⟩

@[simp] abbrev objectHistory (s : AllocatorStore ObjectId AllocId Payload Live Tombstone) :=
  Allocation.Store.objectHistory s

@[simp] abbrev allocationHistory (s : AllocatorStore ObjectId AllocId Payload Live Tombstone) :=
  Allocation.Store.allocationHistory s

def lookup (store : AllocatorStore ObjectId AllocId Payload Live Tombstone) :
    StoreId ObjectId AllocId → Option (StoreEntry Payload Live Tombstone)
  | .object id => (store.objectHistory.lookup id).map StoreEntry.object
  | .allocation id => (store.allocationHistory.lookup id).map StoreEntry.allocation

/-- Project present objects, including zombies, independently of raw allocations. -/
def toObjects (store : AllocatorStore ObjectId AllocId Payload Live Tombstone) :
    Objects ObjectId Payload :=
  store.objectHistory.toObjects

/-- Admit object IDs supported by the given view. The allocation tag cannot
supply a checked object ID even when the underlying ID types coincide. -/
def checkObjectId (store : AllocatorStore ObjectId AllocId Payload Live Tombstone)
    (view : KindView) : StoreId ObjectId AllocId → Option (store.toObjects.PresentId view)
  | .object id => store.toObjects.checkId view id
  | .allocation _ => none

end AllocatorStore

end Silmaril.Machine.SQLite.GlobalState
