module

public import Silmaril.Machine.SQLite.Handle.Defs

/-! Explicit publication and observation of SQLite 3.54.1 opaque handles. -/

public section

namespace Silmaril.Machine.SQLite.PublicHandle

open GlobalState

universe u

inductive Kind where
  | db | stmt | blob | backup
  deriving DecidableEq

@[expose] def Kind.objectKind : Kind → ObjectKind
  | .db => .connection
  | .stmt => .statement
  | .blob => .blob
  | .backup => .backup

@[expose] def childKind : Handle.ChildKind → Kind
  | .statement => .stmt
  | .blob => .blob
  | .backup => .backup

/-- An equality name scoped to one publication history. -/
structure PublicId (kind : Kind) where
  private mk ::
  private index : Nat
  deriving DecidableEq

inductive Role where
  | owned | borrowed
  deriving DecidableEq

/-- The role belongs to the binding. Copying a binding copies its role. -/
structure Binding (kind : Kind) where
  private mk ::
  id : PublicId kind
  role : Role

/-- Append-only publication history. An object lifetime key comes from Handle.HistoryOf. -/
structure Exposure (Id : Type u) where
  private mk ::
  private issued : List (Kind × Id)

namespace Exposure

def empty {Id : Type u} : Exposure Id := ⟨[]⟩

/-- The publication history can grow only by appending fresh names. -/
def Extends {Id : Type u} (before after : Exposure Id) : Prop :=
  ∃ added, after.issued = before.issued ++ added

def names {Id : Type u} (e : Exposure Id) : List ((kind : Kind) × PublicId kind) :=
  e.issued.zipIdx.map fun ((kind, _), index) => ⟨kind, ⟨index⟩⟩

/-- Integration lookup. A retired publication retains its original lifetime key. -/
def lifetime {Id : Type u} (e : Exposure Id) {kind : Kind} (name : PublicId kind) : Option Id := do
  let (actual, key) ← e.issued[name.index]?
  if actual = kind then some key else none

def nameFor {Id : Type u} [DecidableEq Id] (e : Exposure Id) (kind : Kind)
    (key : Id) : Option (PublicId kind) :=
  (e.issued.zipIdx.find? fun (entry, _) => decide (entry = (kind, key))).map
    fun (_, index) => ⟨index⟩

private def issue {Id : Type u} [DecidableEq Id] (e : Exposure Id) (kind : Kind) (key : Id) :
    Option (Binding kind × Exposure Id) :=
  if e.nameFor kind key |>.isSome then none
  else some (⟨⟨e.issued.length⟩, .owned⟩, ⟨e.issued ++ [(kind, key)]⟩)

end Exposure

inductive DbPhase where
  | ready | closeOnly | zombie
  deriving DecidableEq

inductive ChildPhase where
  | active | cleanupOnly
  deriving DecidableEq

/-- The only edges in the public schema relate child handles to published DBs. -/
inductive Node (Ref : Kind → Type) : Kind → Type where
  | db (phase : DbPhase) (reserved : Bool) : Node Ref .db
  | stmt (phase : ChildPhase) (connection : Option (Ref .db)) : Node Ref .stmt
  | blob (phase : ChildPhase) (connection : Option (Ref .db)) : Node Ref .blob
  | backup (phase : ChildPhase) (source destination : Option (Ref .db)) : Node Ref .backup

inductive Root (Ref : Kind → Type) (kind : Kind) where
  | null
  | bound (ref : Ref kind) (role : Role)
  | retired

/-- Tracked slots are supplied by the observer. A missing slot is outside this list. -/
abbrev Roots := List ((kind : Kind) × Nat × Option (Binding kind))

structure Graph (Ref : Kind → Type) where
  nodes : List ((kind : Kind) × Ref kind × Node Ref kind)
  roots : List ((kind : Kind) × Nat × Root Ref kind)

inductive Error where
  | unknownName | missingObject | wrongKind | invalidLifecycle
  deriving DecidableEq

variable {Id Owner : Type u} [BEq Id] [Hashable Id] [LawfulBEq Id] [DecidableEq Id]
  {Other : ObjectKind → Type u} {Ref : Kind → Type}

/-- The reservation is computed over the lifecycle history, including unpublished entries. -/
@[expose] def destinationReserved (h : Handle.HistoryOf Id Owner Other) (db : Id) : Bool :=
  !(h.filter fun _ entry => match entry with
    | .present ⟨.backup, .live, backup⟩ => decide (backup.destination = db)
    | _ => false).isEmpty

/-- Selected live participant identities and phases before erasing unpublished endpoints. -/
@[expose] def childPhase (h : Handle.HistoryOf Id Owner Other) (db : Id) : Except Error ChildPhase :=
  match h.lookup db with
  | some (.present ⟨.connection, .live, ⟨_, .ready⟩⟩) => .ok .active
  | some (.present ⟨.connection, .zombie, ⟨_, .ready⟩⟩) => .ok .cleanupOnly
  | _ => .error .invalidLifecycle

/-- Decode a published lifetime from the landed history. Freed names have no node. -/
@[expose] def readNode (h : Handle.HistoryOf Id Owner Other) (ref : Id → Option (Ref .db)) (kind : Kind)
    (key : Id) : Except Error (Option (Node Ref kind)) :=
  match kind, h.lookup key with
  | _, none => .error .missingObject
  | k, some (.freed kind) =>
      if k.objectKind = kind then .ok none else .error .wrongKind
  | .db, some (.present ⟨.connection, state, connection⟩) =>
      match state, connection.admission with
      | .live, .ready => .ok (some (.db .ready (destinationReserved h key)))
      | .live, .closeOnly => .ok (some (.db .closeOnly false))
      | .zombie, .ready => .ok (some (.db .zombie false))
      | .zombie, .closeOnly => .error .invalidLifecycle
  | .stmt, some (.present ⟨.statement, .live, child⟩) => do
      return some (.stmt (← childPhase h child.source) (ref child.source))
  | .blob, some (.present ⟨.blob, .live, child⟩) => do
      return some (.blob (← childPhase h child.source) (ref child.source))
  | .backup, some (.present ⟨.backup, .live, backup⟩) => do
      let phase ← childPhase h backup.source
      match h.lookup backup.destination with
      | some (.present ⟨.connection, .live, ⟨_, .ready⟩⟩) =>
          if backup.source = backup.destination then .error .invalidLifecycle
          else .ok (some (.backup phase (ref backup.source) (ref backup.destination)))
      | _ => .error .invalidLifecycle
  | k, some (.present object) =>
      if k.objectKind = object.kind then .error .invalidLifecycle else .error .wrongKind

@[expose] def observeRoot (e : Exposure Id) (h : Handle.HistoryOf Id Owner Other)
    {kind : Kind} (root : Option (Binding kind)) : Except Error (Root PublicId kind) := do
  let some binding := root | return .null
  let some key := e.lifetime binding.id | throw .unknownName
  match h.lookup key with
  | none => throw .missingObject
  | some (.freed actual) =>
      if actual = kind.objectKind then return .retired else throw .wrongKind
  | some (.present object) =>
      if object.kind = kind.objectKind then return .bound binding.id binding.role else throw .wrongKind

/-- Project only issued names, with edges to other issued names. -/
@[expose] def projectIds (e : Exposure Id) (h : Handle.HistoryOf Id Owner Other) (roots : Roots) :
    Except Error (Graph PublicId) := do
  let rows ← e.names.mapM fun ⟨kind, name⟩ => do
    let some key := e.lifetime name | throw .unknownName
    return (← readNode h (e.nameFor .db) kind key).map fun node => ⟨kind, name, node⟩
  let slots ← roots.mapM fun ⟨kind, slot, binding⟩ => do
    return ⟨kind, slot, ← observeRoot e h binding⟩
  return ⟨rows.filterMap id, slots⟩

inductive Call where
  | open
  | prepare (db : Binding .db) (input : Handle.PrepareInput)
  | openBlob (db : Binding .db)
  | backupInit (source destination : Binding .db)
  | close (mode : Handle.CloseMode) (db : Option (Binding .db))
  | release (kind : Handle.ChildKind) (binding : Option (Binding (childKind kind)))

inductive Reply where
  | opened (status : Handle.Status) (db : Option (Binding .db))
  | prepared (status : Handle.Status) (stmt : Option (Binding .stmt))
  | blob (binding : Binding .blob)
  | backup (binding : Binding .backup)
  | status (status : Handle.Status)

@[expose] def activeKey (e : Exposure Id) (h : Handle.HistoryOf Id Owner Other)
    {kind : Kind} (binding : Binding kind) : Option Id := do
  let key ← e.lifetime binding.id
  let some (.present object) := h.lookup key | none
  if object.state = .live ∧ object.kind = kind.objectKind then some key else none

private def ownedKey (e : Exposure Id) (h : Handle.HistoryOf Id Owner Other)
    {kind : Kind} (binding : Binding kind) : Option Id :=
  if binding.role = .owned then activeKey e h binding else none

def translate (e : Exposure Id) (h : Handle.HistoryOf Id Owner Other) :
    Call → Option (Handle.Call Id)
  | .open => some .open
  | .prepare db input => (activeKey e h db).map fun key => .prepare key input
  | .openBlob db => (activeKey e h db).map .openBlob
  | .backupInit source destination => do
      return .backupInit (← activeKey e h source) (← activeKey e h destination)
  | .close mode db => (db.mapM (ownedKey e h)).map (.close mode)
  | .release kind binding => (binding.mapM (ownedKey e h)).map (.release kind)

private def publish (e : Exposure Id) (kind : Kind) (key : Option Id) :
    Option (Option (Binding kind) × Exposure Id) :=
  match key with
  | none => some (none, e)
  | some key => (e.issue kind key).map fun (binding, next) => (some binding, next)

/-- The lifecycle reply determines publication. Reaping remains an internal witness. -/
def exposeReply (e : Exposure Id) : Call → Handle.Reply Id → Option (Reply × Exposure Id)
  | .open, .opened status key =>
      (publish e .db key).map fun (binding, next) => (.opened status binding, next)
  | .prepare .., .prepared status key =>
      (publish e .stmt key).map fun (binding, next) => (.prepared status binding, next)
  | .openBlob _, .created key =>
      (e.issue .blob key).map fun (binding, next) => (.blob binding, next)
  | .backupInit .., .created key =>
      (e.issue .backup key).map fun (binding, next) => (.backup binding, next)
  | .close .., .status status | .release .., .released status _ => some (.status status, e)
  | _, _ => none

/-- The public transition checks the binding, runs the landed lifecycle relation, and publishes
the reply. A retained binding becomes unusable as soon as its lifetime is freed. -/
@[expose] def Step (actor : Owner) (registry : List Id) (call : Call)
    (before : Handle.HistoryOf Id Owner Other) (exposure : Exposure Id) (reply : Reply)
    (after : Handle.HistoryOf Id Owner Other) (next : Exposure Id) : Prop :=
  ∃ coreCall coreReply, translate exposure before call = some coreCall ∧
    Handle.Step actor registry coreCall before coreReply after ∧
    exposeReply exposure call coreReply = some (reply, next)

/-- Read-only `sqlite3_db_handle` slice. A non-null result borrows an already published,
ready and available parent through a live statement. -/
def dbAlias [DecidableEq Owner] (actor : Owner) (h : Handle.HistoryOf Id Owner Other)
    (e : Exposure Id) : Option (Binding .stmt) → Option (Option (Binding .db))
  | none => some none
  | some binding => do
    let some key := activeKey e h binding | none
    let some (.present ⟨.statement, .live, child⟩) := h.lookup key | none
    let some (.present ⟨.connection, .live, ⟨owner, .ready⟩⟩) := h.lookup child.source | none
    if owner = actor ∧ destinationReserved h child.source = false then
      let some name := e.nameFor .db child.source | none
      some (some ⟨name, .borrowed⟩)
    else none

end Silmaril.Machine.SQLite.PublicHandle
