module

public import Silmaril.Semantics.Resource.Defs
public import Silmaril.Machine.SQLite.GlobalState.Store.Allocator.Defs

/-! Resource-level contracts for SQLite's public allocation family. -/

@[expose] public section

namespace Silmaril.Machine.SQLite.Allocator

open GlobalState

universe u v p f o

export Silmaril.Machine.Allocation
  (Block Block.mk Block.family Block.owner Block.requested Block.usable
   Block.requested_pos Block.requested_le_usable Call Call.malloc Call.free Call.realloc
   Reply Reply.pointer Reply.freed writes)

/-- The default and maximum build-time value of `SQLITE_MAX_ALLOCATION_SIZE`. -/
def maxAllocationSize : Nat := 2147483391

abbrev Scope (Family : Type f) (Owner : Type o) :=
  Allocation.Scope maxAllocationSize Family Owner

namespace Scope

variable {Family : Type f} {Owner : Type o}

@[match_pattern] abbrev mk (family : Family) (owner : Owner) (maxRequest : Nat)
    (maxRequest_supported : maxRequest ≤ maxAllocationSize) : Scope Family Owner :=
  ⟨family, owner, maxRequest, maxRequest_supported⟩

abbrev family (s : Scope Family Owner) := Allocation.Scope.family s
abbrev owner (s : Scope Family Owner) := Allocation.Scope.owner s
abbrev maxRequest (s : Scope Family Owner) := Allocation.Scope.maxRequest s

theorem maxRequest_supported (s : Scope Family Owner) : s.maxRequest ≤ maxAllocationSize :=
  Allocation.Scope.maxRequest_supported s

end Scope

abbrev Scope.Owns {Family : Type f} {Owner : Type o}
    (scope : Scope Family Owner) (block : Block Family Owner) : Prop :=
  Allocation.Scope.Owns scope block

abbrev Scope.block {Family : Type f} {Owner : Type o} (scope : Scope Family Owner)
    (request : Int) (usable : Nat) (positive : 0 < request)
    (fits : request.toNat ≤ usable) : Block Family Owner :=
  Allocation.Scope.block scope request usable positive fits

/-- The shared finite store, using full block metadata while live and a
reserved token with unit metadata after retirement. -/
abbrev State (ObjectId : Type v) [BEq ObjectId] [Hashable ObjectId]
    (Id : Type u) [BEq Id] [Hashable Id] (Payload : ObjectKind → Type p)
    (Family : Type f) (Owner : Type o) :=
  AllocatorStore ObjectId Id Payload (Block Family Owner) Unit

variable {ObjectId : Type v} [BEq ObjectId] [Hashable ObjectId]
  {Id : Type u} [BEq Id] [Hashable Id] [LawfulBEq Id]
  {Payload : ObjectKind → Type p} {Family : Type f} {Owner : Type o}

def State.lookupAllocation (state : State ObjectId Id Payload Family Owner) (id : Id) :
    Option (AllocationEntry (Block Family Owner) Unit) :=
  Allocation.State.lookupAllocation state id

/-- A single table edit. The transition rules supply the guards for its use. -/
def State.writeAllocation (state : State ObjectId Id Payload Family Owner) (id : Id)
    (entry : AllocationEntry (Block Family Owner) Unit) :
    State ObjectId Id Payload Family Owner :=
  Allocation.State.writeAllocation state id entry

/-- Capability to operate on an existing block in this snapshot. -/
def OwnsAt (scope : Scope Family Owner) (state : State ObjectId Id Payload Family Owner)
    (id : Id) (block : Block Family Owner) : Prop :=
  state.lookupAllocation id = some (.live block) ∧ scope.Owns block

/-- Specialize the history rules without changing the independent object store. -/
abbrev Step (scope : Scope Family Owner) :
    Call Id → State ObjectId Id Payload Family Owner → Reply Id → State ObjectId Id Payload Family Owner → Prop :=
  Allocation.Step scope

export Silmaril.Machine.Allocation
  (Step.mallocNonpositive Step.mallocFailure Step.mallocSuccess Step.freeNull Step.freeLive
   Step.reallocNull Step.reallocNonpositive Step.reallocFailure Step.reallocInPlace Step.reallocMoved)

def contract (scope : Scope Family Owner) :
    Semantics.Resource.Contract (State ObjectId Id Payload Family Owner)
      (Call Id) (Reply Id) (StoreId ObjectId Id) where
  step := Step scope
  writes input reply := (writes input reply).map StoreId.allocation

end Silmaril.Machine.SQLite.Allocator
