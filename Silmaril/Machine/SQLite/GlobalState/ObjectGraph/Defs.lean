module

public import Silmaril.Machine.SQLite.GlobalState.StatePayload
public import Silmaril.Machine.SQLite.GlobalState.Store.Allocator.Thms
public import Silmaril.Machine.SQLite.Allocator.Defs
public import Silmaril.Machine.SQLite.Handle.Defs

/-! Selected SQLite 3.54.1 object storage and pointer observations. -/

@[expose] public section

namespace Silmaril.Machine.SQLite.GlobalState.ObjectGraph

/-- Byte address in the modeled machine address space. Zero is reserved. -/
structure Address where
  value : Nat
  deriving DecidableEq, Repr

/-- Heap provenance is the allocation lifetime token from the resource store.
Static storage, such as a built-in VFS descriptor, has its own identity space. -/
inductive AllocationId (HeapId : Type) where
  | heap (id : HeapId)
  | static (slot : Nat)
  deriving DecidableEq, Repr

/-- A non-null pointer to the start of a tracked object. Nullable slots use
`Option`; the provenance travels with the address even across allocation reuse. -/
structure Pointer (HeapId : Type) (kind : ObjectKind) where
  allocation : AllocationId HeapId
  offset : Nat
  address : Address
  deriving DecidableEq, Repr

/-- The scalar Unix `unixFile.h` observation belongs to the OS interface. -/
structure UnixFd where
  value : Int
  deriving DecidableEq, Repr

structure Storage where
  base : Address
  size : Nat
  deriving DecidableEq, Repr

def Storage.Within (storage : Storage) (addressLimit : Nat) : Prop :=
  0 < storage.base.value ∧ 0 < storage.size ∧ storage.base.value + storage.size ≤ addressLimit

instance (storage : Storage) (addressLimit : Nat) : Decidable (storage.Within addressLimit) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The location of one tracked object within its backing storage. The layout
supplier gives the extent and alignment for each object in the selected build. -/
structure Location (HeapId : Type) where
  allocation : AllocationId HeapId
  offset : Nat
  size : Nat
  alignment : Nat
  deriving DecidableEq, Repr

def Location.Fits {HeapId : Type} (loc : Location HeapId) (storage : Storage) : Prop :=
  0 < loc.size ∧ loc.offset + loc.size ≤ storage.size ∧
    0 < loc.alignment ∧ (storage.base.value + loc.offset) % loc.alignment = 0

instance {HeapId : Type} (loc : Location HeapId) (storage : Storage) :
    Decidable (loc.Fits storage) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Disjointness of half-open byte intervals. -/
def DisjointRanges (start size otherStart otherSize : Nat) : Prop :=
  start + size ≤ otherStart ∨ otherStart + otherSize ≤ start

/-- Selected object-to-object slots. Indexed slots can be absent. Untyped
callbacks, byte views, and `Vdbe.ppVPrev` link-slot addresses are outside this type. -/
inductive Field : ObjectKind → ObjectKind → Type where
  | connectionVfs : Field .connection .vfs
  | firstStatement : Field .connection .statement
  | backend (index : Nat) : Field .connection .btree
  | statementConnection : Field .statement .connection
  | nextStatement : Field .statement .statement
  | cursorBtree (index : Nat) : Field .statement .btree
  | blobConnection : Field .blob .connection
  | blobStatement : Field .blob .statement
  | backupSourceConnection : Field .backup .connection
  | backupSourceBtree : Field .backup .btree
  | backupDestinationConnection : Field .backup .connection
  | backupDestinationBtree : Field .backup .btree
  | backupNext : Field .backup .backup
  | btreeConnection : Field .btree .connection
  | btreePager : Field .btree .pager
  | pagerVfs : Field .pager .vfs
  | pagerCache : Field .pager .pageCache
  | pagerMainFile : Field .pager .file
  | pagerJournal : Field .pager .file
  | pagerSubjournal : Field .pager .file
  | pagerBackup : Field .pager .backup

/-- Outer `none` means there is no selected slot; `some none` is a null slot. -/
def Field.read {Ref : ObjectKind → Type} {source target : ObjectKind} :
    Field source target → ObjectFields Ref source → Option (Option (Ref target))
  | .connectionVfs, fields => some fields.vfs
  | .firstStatement, fields => some fields.firstStatement
  | .backend index, fields => fields.backends[index]?.map BackendSlot.btree
  | .statementConnection, fields => some (some fields.connection)
  | .nextStatement, fields => some fields.next
  | .cursorBtree index, fields => do
      let slot ← fields.btreeCursors[index]?
      pure (slot.map BtreeCursorFields.btree)
  | .blobConnection, fields => some (some fields.connection)
  | .blobStatement, fields => some fields.statement
  | .backupSourceConnection, fields => some (some fields.sourceConnection)
  | .backupSourceBtree, fields => some (some fields.sourceBtree)
  | .backupDestinationConnection, fields => some (some fields.destinationConnection)
  | .backupDestinationBtree, fields => some fields.destinationBtree
  | .backupNext, fields => match fields.notification with
    | .detached => none
    | .attached next => some next
  | .btreeConnection, fields => some (some fields.connection)
  | .btreePager, fields => some (some fields.content.pager)
  | .pagerVfs, fields => some (some fields.vfs)
  | .pagerCache, fields => some (some fields.cache)
  | .pagerMainFile, fields => some (some fields.mainFile)
  | .pagerJournal, fields => some (some fields.journal)
  | .pagerSubjournal, fields => some (some fields.subjournal)
  | .pagerBackup, fields => some fields.backupHead

/-- A selected native handle slot supplied to the internal snapshot.
`supported` classifies the handle's kind. Publication and API admission
are separate observations. -/
structure HandleRoot where
  kind : ObjectKind
  supported : KindView.publicHandles.supports kind = true
  target : Option (LocalId kind)

/-- Entry slots for internal traversal and registry observation. -/
structure Roots where
  handles : List HandleRoot
  /-- The head is `vfsList` and consecutive entries are linked by `pNext`. -/
  vfs : List (LocalId .vfs)

structure Node (HeapId : Type) (kind : ObjectKind) where
  location : Location HeapId
  storage : Storage
  state : PresentState
  fields : LocalFields kind

def Node.pointer {HeapId : Type} {kind : ObjectKind} (node : Node HeapId kind) :
    Pointer HeapId kind :=
  ⟨node.location.allocation, node.location.offset,
    ⟨node.storage.base.value + node.location.offset⟩⟩

/-- A finite candidate realization. The allocator and Handle contracts can use
`resources` directly. The indexed store carries the wider struct payloads. -/
structure Snapshot (HeapId Family Owner : Type) [BEq HeapId] [Hashable HeapId] where
  resources : Allocator.State TaggedId HeapId (Handle.Payload TaggedId Owner LocalFields) Family Owner
  fields : IndexedStore
  addressLimit : Nat
  heapBases : Std.ExtHashMap HeapId Address
  staticStorage : Std.ExtHashMap Nat Storage
  locations : Std.ExtHashMap TaggedId (Location HeapId)
  roots : Roots

namespace Snapshot

variable {HeapId Family Owner : Type} [BEq HeapId] [Hashable HeapId] [LawfulBEq HeapId]
variable (g : Snapshot HeapId Family Owner)

def storage (id : AllocationId HeapId) : Option Storage :=
  (match id with
    | .static slot => g.staticStorage.get? slot
    | .heap heapId => do
      let .live block ← g.resources.lookupAllocation heapId | none
      let base ← g.heapBases.get? heapId
      pure ⟨base, block.usable⟩).filter fun block => decide (block.Within g.addressLimit)

/-- Resolve an object ID to its resident, type-correct node. A zombie connection
keeps its storage and state; admission to API calls still uses Handle guards. -/
def node {kind : ObjectKind} (id : LocalId kind) : Option (Node HeapId kind) := do
  let fields ← g.fields.lookup id
  let .present object ← g.resources.objectHistory.lookup id.tagged | none
  let loc ← g.locations.get? id.tagged
  let block ← g.storage loc.allocation
  if object.kind = kind ∧ loc.Fits block then some ⟨loc, block, object.state, fields⟩ else none

def pointerTo {kind : ObjectKind} (id : LocalId kind) : Option (Pointer HeapId kind) :=
  (g.node id).map Node.pointer

def Resolves {kind : ObjectKind} (pointer : Pointer HeapId kind) (id : LocalId kind) : Prop :=
  g.pointerTo id = some pointer

/-- Encode a nullable slot. Outer `none` means a non-null ID lacks a node. -/
def reference {kind : ObjectKind} (id : Option (LocalId kind)) :
    Option (Option (Pointer HeapId kind)) :=
  match id with
  | none => some none
  | some target => (g.pointerTo target).map some

def follow {source target : ObjectKind} (id : LocalId source) (field : Field source target) :
    Option (Option (Pointer HeapId target)) := do
  let owner ← g.node id
  let target ← field.read owner.fields
  g.reference target

/-- Check a concrete source pointer and its selected field value. Null values
are admitted at nullable slots and there is no edge out of an absent slot. -/
def Edge {source target : ObjectKind} (id : LocalId source) (field : Field source target)
    (sourcePointer : Pointer HeapId source) (targetPointer : Option (Pointer HeapId target)) : Prop :=
  g.Resolves sourcePointer id ∧ g.follow id field = some targetPointer

def handleRoot (index : Nat) : Option ((kind : ObjectKind) × Option (Pointer HeapId kind)) := do
  let root ← g.roots.handles[index]?
  let pointer ← g.reference root.target
  pure ⟨root.kind, pointer⟩

def vfsRoot : Option (Option (Pointer HeapId .vfs)) :=
  g.reference g.roots.vfs.head?

/-- Observe `pNext` of the registered descriptor in the given list position. -/
def vfsNext (index : Nat) : Option (Option (Pointer HeapId .vfs)) := do
  let owner ← g.roots.vfs[index]?
  let _ ← g.node owner
  g.reference g.roots.vfs[index + 1]?

/-- The order of the typed extents carved out by `sqlite3PagerOpen`. -/
def PagerLayout (id : LocalId .pager) (fields : LocalFields .pager) : Prop :=
  ∃ heapId pager cache main subjournal journal,
    g.node id = some pager ∧ g.node fields.cache = some cache ∧
    g.node fields.mainFile = some main ∧ g.node fields.subjournal = some subjournal ∧
    g.node fields.journal = some journal ∧
    pager.location.allocation = .heap heapId ∧
    cache.location.allocation = .heap heapId ∧
    main.location.allocation = .heap heapId ∧
    subjournal.location.allocation = .heap heapId ∧
    journal.location.allocation = .heap heapId ∧
    pager.location.offset = 0 ∧
    pager.location.offset + pager.location.size ≤ cache.location.offset ∧
    cache.location.offset + cache.location.size ≤ main.location.offset ∧
    main.location.offset + main.location.size ≤ subjournal.location.offset ∧
    subjournal.location.offset + subjournal.location.size ≤ journal.location.offset

end Snapshot

/-- Match the handle contract's link metadata and the retained struct payloads.
Handle ownership and admission remain in the resource store. -/
def PayloadAgrees {Owner : Type} : (kind : ObjectKind) →
    Handle.Payload TaggedId Owner LocalFields kind → LocalFields kind → Prop
  | .connection, _, _ => True
  | .statement, entry, fields => entry.source = fields.connection.tagged
  | .blob, entry, fields => entry.source = fields.connection.tagged
  | .backup, entry, fields =>
    entry.source = fields.sourceConnection.tagged ∧ entry.destination = fields.destinationConnection.tagged
  | .vfs, entry, fields => entry = fields
  | .file, entry, fields => entry = fields
  | .pageCache, entry, fields => entry = fields
  | .pager, entry, fields => entry = fields
  | .btree, entry, fields => entry = fields

/-- Full agreement for the selected resident snapshot. The disjointness clauses
apply to simultaneously live storage and tracked object extents. Multiple slots
may point to one node. -/
structure Snapshot.Represents {HeapId Family Owner : Type}
    [BEq HeapId] [Hashable HeapId] [LawfulBEq HeapId] (g : Snapshot HeapId Family Owner) : Prop where
  fieldDomain : ∀ id : TaggedId, (g.fields.lookup id.localId).isSome → (g.node id.localId).isSome
  resourceDomain : ∀ id, (g.resources.toObjects.lookup id).isSome → (g.node id.localId).isSome
  payload : ∀ {kind} (id : LocalId kind) {state entry fields},
    g.resources.objectHistory.lookup id.tagged = some (.present ⟨kind, state, entry⟩) →
    g.fields.lookup id = some fields → PayloadAgrees kind entry fields
  storageDisjoint : ∀ {first second a b}, first ≠ second →
    g.storage first = some a → g.storage second = some b →
    DisjointRanges a.base.value a.size b.base.value b.size
  objectsDisjoint : ∀ {kind otherKind} {id : LocalId kind} {other : LocalId otherKind} {a b},
    id.tagged ≠ other.tagged → g.node id = some a → g.node other = some b →
    a.location.allocation = b.location.allocation →
    DisjointRanges a.location.offset a.location.size b.location.offset b.location.size
  pagerLayout : ∀ {id fields}, g.fields.lookup id = some fields → g.PagerLayout id fields
  targetsPresent : ∀ {source target} {id : LocalId source} {fields} (field : Field source target)
    {targetId : LocalId target}, g.fields.lookup id = some fields →
    field.read fields = some (some targetId) → (g.node targetId).isSome
  handlesPresent : ∀ root ∈ g.roots.handles, (g.reference root.target).isSome
  vfsNodup : g.roots.vfs.Nodup
  vfsPresent : ∀ id ∈ g.roots.vfs, ∃ node, g.node id = some node ∧ node.state = .live

end Silmaril.Machine.SQLite.GlobalState.ObjectGraph
