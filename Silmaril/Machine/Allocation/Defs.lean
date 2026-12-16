module

public import Std.Data.ExtHashMap.Basic

/-! Finite allocation histories. A profile chooses a request ceiling and the
type of an independent object history. No operation edits that history. -/

@[expose] public section

namespace Silmaril.Machine.Allocation

universe u v w l t f o

/-- Metadata carried by a live allocation and by its tombstone can differ.
A never-issued allocation ID has no table entry. -/
inductive AllocationEntry (Live : Type l) (Tombstone : Type t) where
  | live (metadata : Live)
  | freed (metadata : Tombstone)
  deriving DecidableEq, Repr

/-- Finite history of raw allocator blocks. Block identity is supplied by the caller. -/
abbrev AllocationHistory (AllocId : Type v) [BEq AllocId] [Hashable AllocId]
    (Live : Type l) (Tombstone : Type t) := Std.ExtHashMap AllocId (AllocationEntry Live Tombstone)

namespace AllocationHistory

variable {AllocId : Type v} [BEq AllocId] [Hashable AllocId] [LawfulBEq AllocId]
variable {Live : Type l} {Tombstone : Type t}

def lookup (history : AllocationHistory AllocId Live Tombstone) (id : AllocId) :
    Option (AllocationEntry Live Tombstone) :=
  Std.ExtHashMap.get? history id

def Fresh (history : AllocationHistory AllocId Live Tombstone) (id : AllocId) : Prop :=
  history.lookup id = none

end AllocationHistory

structure Store (Frame : Type v) (Id : Type u) [BEq Id] [Hashable Id]
    (Live : Type l) (Tombstone : Type t) where
  objectHistory : Frame
  allocationHistory : AllocationHistory Id Live Tombstone

/-- The live allocation metadata. The requested extent is positive and lies
within the extent reported by the allocation implementation. -/
structure Block (Family : Type f) (Owner : Type o) where
  family : Family
  owner : Owner
  requested : Nat
  usable : Nat
  requested_pos : 0 < requested
  requested_le_usable : requested ≤ usable
  deriving DecidableEq, Repr

variable {ceiling : Nat}

/-- Which allocator implementation and owner the caller is authorized to use,
with the request limit for this initialized profile. -/
structure Scope (ceiling : Nat) (Family : Type f) (Owner : Type o) where
  family : Family
  owner : Owner
  maxRequest : Nat
  maxRequest_supported : maxRequest ≤ ceiling

def Scope.Owns {Family : Type f} {Owner : Type o}
    (scope : Scope ceiling Family Owner) (block : Block Family Owner) : Prop :=
  block.family = scope.family ∧ block.owner = scope.owner

abbrev Scope.block {Family : Type f} {Owner : Type o} (scope : Scope ceiling Family Owner)
    (request : Int) (usable : Nat) (positive : 0 < request)
    (fits : request.toNat ≤ usable) : Block Family Owner :=
  ⟨scope.family, scope.owner, request.toNat, usable, Int.pos_iff_toNat_pos.mp positive, fits⟩

/-- Pointers are either null or abstract allocation identities. -/
inductive Call (Id : Type u) where
  | malloc (request : Int)
  | free (pointer : Option Id)
  | realloc (pointer : Option Id) (request : Int)
  deriving DecidableEq, Repr

inductive Reply (Id : Type u) where
  | pointer (value : Option Id)
  | freed
  deriving DecidableEq, Repr

/-- A footprint computed from the public call and its reply. A nonpositive
resize can retire its input even though the returned pointer is null. -/
def writes {Id : Type u} : Call Id → Reply Id → List Id
  | .malloc _, .pointer pointer
  | .realloc none _, .pointer pointer => pointer.toList
  | .free (some id), .freed => [id]
  | .realloc (some old) _, .pointer (some new) => [old, new]
  | .realloc (some id) request, .pointer none => if request ≤ 0 then [id] else []
  | _, _ => []

abbrev State (Frame : Type v) (Id : Type u) [BEq Id] [Hashable Id]
    (Family : Type f) (Owner : Type o) :=
  Store Frame Id (Block Family Owner) Unit

variable {Frame : Type v} {Id : Type u} [BEq Id] [Hashable Id] [LawfulBEq Id]
  {Family : Type f} {Owner : Type o}

/-- Keep the entire table (including tombstones) beside a different object history. -/
def State.reframe {Other : Type w} (state : State Frame Id Family Owner) (objects : Other) :
    State Other Id Family Owner :=
  ⟨objects, state.allocationHistory⟩

abbrev State.lookupAllocation (state : State Frame Id Family Owner) (id : Id) :
    Option (AllocationEntry (Block Family Owner) Unit) :=
  AllocationHistory.lookup state.allocationHistory id

/-- A single table edit. The transition rules supply the guards for its use. -/
abbrev State.writeAllocation (state : State Frame Id Family Owner) (id : Id)
    (entry : AllocationEntry (Block Family Owner) Unit) :
    State Frame Id Family Owner :=
  { state with allocationHistory := state.allocationHistory.insert id entry }

/-- Capability to operate on an existing block in this snapshot. -/
def OwnsAt (scope : Scope ceiling Family Owner) (state : State Frame Id Family Owner)
    (id : Id) (block : Block Family Owner) : Prop :=
  state.lookupAllocation id = some (.live block) ∧ scope.Owns block

/-- Outcomes for initialized public allocator calls. Invalid non-null
arguments have no transition under the supplied family and owner. -/
inductive Step (scope : Scope ceiling Family Owner) :
    Call Id → State Frame Id Family Owner → Reply Id → State Frame Id Family Owner → Prop
  | mallocNonpositive {request before} (nonpositive : request ≤ 0) :
      Step scope (.malloc request) before (.pointer none) before
  | mallocFailure {request before} (positive : 0 < request) :
      Step scope (.malloc request) before (.pointer none) before
  | mallocSuccess {request before id usable}
      (positive : 0 < request) (withinLimit : request.toNat ≤ scope.maxRequest)
      (fits : request.toNat ≤ usable) (fresh : before.lookupAllocation id = none) :
      Step scope (.malloc request) before (.pointer (some id))
        (before.writeAllocation id (.live (scope.block request usable positive fits)))
  | freeNull {before} : Step scope (.free none) before .freed before
  | freeLive {before id block} (owned : OwnsAt scope before id block) :
      Step scope (.free (some id)) before .freed (before.writeAllocation id (.freed ()))
  | reallocNull {request before pointer after}
      (alloc : Step scope (.malloc request) before (.pointer pointer) after) :
      Step scope (.realloc none request) before (.pointer pointer) after
  | reallocNonpositive {request before id block}
      (nonpositive : request ≤ 0) (owned : OwnsAt scope before id block) :
      Step scope (.realloc (some id) request) before (.pointer none) (before.writeAllocation id (.freed ()))
  | reallocFailure {request before id block}
      (positive : 0 < request) (owned : OwnsAt scope before id block) :
      Step scope (.realloc (some id) request) before (.pointer none) before
  | reallocInPlace {request before id block usable}
      (positive : 0 < request) (withinLimit : request.toNat ≤ scope.maxRequest)
      (fits : request.toNat ≤ usable) (owned : OwnsAt scope before id block) :
      Step scope (.realloc (some id) request) before (.pointer (some id))
        (before.writeAllocation id (.live (scope.block request usable positive fits)))
  | reallocMoved {request before old new block usable}
      (positive : 0 < request) (withinLimit : request.toNat ≤ scope.maxRequest)
      (fits : request.toNat ≤ usable) (owned : OwnsAt scope before old block)
      (fresh : before.lookupAllocation new = none) :
      Step scope (.realloc (some old) request) before (.pointer (some new))
        ((before.writeAllocation old (.freed ())).writeAllocation new
          (.live (scope.block request usable positive fits)))

end Silmaril.Machine.Allocation
