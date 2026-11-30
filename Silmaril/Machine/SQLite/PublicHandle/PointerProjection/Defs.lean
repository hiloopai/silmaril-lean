module

public import Silmaril.Machine.SQLite.GlobalState.ObjectGraph.Defs
public import Silmaril.Machine.SQLite.PublicHandle.Defs

/-! A snapshot projection of explicitly published, typed SQLite pointers. -/

public section

namespace Silmaril.Machine.SQLite.PublicHandle.PointerProjection

open GlobalState
open GlobalState.ObjectGraph (Field Pointer Snapshot)

/-- A typed public pointer reference. The backing token, address and offset stay opaque. -/
structure Ref (HeapId : Type) (kind : Kind) where
  private mk ::
  private pointer : Pointer HeapId kind.objectKind
  deriving DecidableEq

/-- The integration boundary can submit an observed pointer for resolution. -/
def Ref.ofPointer {HeapId : Type} {kind : Kind} (pointer : Pointer HeapId kind.objectKind) :
    Ref HeapId kind := ⟨pointer⟩

theorem Ref.ofPointer_inj {HeapId : Type} {kind : Kind} {p q : Pointer HeapId kind.objectKind} :
    Ref.ofPointer (kind := kind) p = Ref.ofPointer q ↔ p = q := by
  simp [Ref.ofPointer]

abbrev NameLookup (HeapId : Type) := (kind : Kind) → Ref HeapId kind → Option (PublicId kind)

inductive Error where
  | publicHandle (error : PublicHandle.Error)
  | missingPointer
  | inconsistentField
  | unnamedPointer
  deriving DecidableEq

variable {HeapId Family Owner : Type} [BEq HeapId] [Hashable HeapId] [LawfulBEq HeapId]

/-- The tag is checked even for an explicitly issued key. -/
@[expose] def localId (kind : Kind) (key : TaggedId) : Option (LocalId kind.objectKind) :=
  if key.kind = kind.objectKind then some ⟨key.slot⟩ else none

/-- Resolve a published name to the current resident pointer, including zombie storage. -/
@[expose] def publishedPointer (g : Snapshot HeapId Family Owner) (e : Exposure TaggedId)
    {kind : Kind} (name : PublicId kind) : Option (Ref HeapId kind) := do
  let key ← e.lifetime name
  let id ← localId kind key
  return Ref.ofPointer (← g.pointerTo id)

/-- The connection fields retained by the public schema. -/
@[expose] def connectionName {kind : Kind} (node : PublicHandle.Node PublicId kind) :
    Field kind.objectKind .connection → Option (PublicId .db) :=
  match node with
  | .db .. => fun field => nomatch field
  | .stmt _ db => fun | .statementConnection => db
  | .blob _ db => fun | .blobConnection => db
  | .backup _ source destination => fun
    | .backupSourceConnection => source
    | .backupDestinationConnection => destination

/-- Read the Handle metadata for one of the public connection fields. -/
@[expose] def connectionKey {Owner : Type} : (kind : Kind) →
    Field kind.objectKind .connection → Handle.Payload TaggedId Owner LocalFields kind.objectKind → TaggedId
  | .db, field, _ => nomatch field
  | .stmt, .statementConnection, entry => entry.source
  | .blob, .blobConnection, entry => entry.source
  | .backup, .backupSourceConnection, entry => entry.source
  | .backup, .backupDestinationConnection, entry => entry.destination

@[expose] def traverseNode {A B : Kind → Type} {kind : Kind}
    (edge : Field kind.objectKind .connection → A .db → Except Error (B .db)) :
    PublicHandle.Node A kind → Except Error (PublicHandle.Node B kind)
  | .db phase reserved => pure (.db phase reserved)
  | .stmt phase db => return .stmt phase (← db.mapM (edge .statementConnection))
  | .blob phase db => return .blob phase (← db.mapM (edge .blobConnection))
  | .backup phase source destination => do
    return .backup phase (← source.mapM (edge .backupSourceConnection))
      (← destination.mapM (edge .backupDestinationConnection))

@[expose] def traverseRoot {A B : Kind → Type} {kind : Kind} (ref : A kind → Except Error (B kind)) :
    Root A kind → Except Error (Root B kind)
  | .null => pure .null
  | .retired => pure .retired
  | .bound value role => return .bound (← ref value) role

@[expose] def requirePointer (g : Snapshot HeapId Family Owner) (e : Exposure TaggedId)
    {kind : Kind} (name : PublicId kind) : Except Error (Ref HeapId kind) := do
  let some pointer := publishedPointer g e name | throw .missingPointer
  return pointer

/-- Read one visible connection edge and verify it against its published endpoint. -/
@[expose] def concreteEdge [DecidableEq HeapId] (g : Snapshot HeapId Family Owner) (e : Exposure TaggedId)
    {kind : Kind} (source : LocalId kind.objectKind) (field : Field kind.objectKind .connection)
    (target : PublicId .db) : Except Error (Ref HeapId .db) := do
  let pointer ← requirePointer g e target
  let actual := (g.follow source field).map (Option.map (Ref.ofPointer (kind := .db)))
  if actual = some (some pointer) then return pointer
  else throw .inconsistentField

abbrev NodeRow (A : Kind → Type) := (kind : Kind) × A kind × PublicHandle.Node A kind
abbrev RootRow (A : Kind → Type) := (kind : Kind) × Nat × Root A kind

@[expose] def pointerRow [DecidableEq HeapId] (g : Snapshot HeapId Family Owner) (e : Exposure TaggedId)
    (entry : (kind : Kind) × PublicId kind) : Except Error (Option (NodeRow (Ref HeapId))) := do
  let ⟨kind, name⟩ := entry
  let some key := e.lifetime name | throw (.publicHandle .unknownName)
  let node ← (readNode g.resources.objectHistory (e.nameFor .db) kind key).mapError .publicHandle
  node.mapM fun value => do
    let some id := localId kind key | throw .missingPointer
    return ⟨kind, ← requirePointer g e name, ← traverseNode (concreteEdge g e id) value⟩

@[expose] def pointerRoot (g : Snapshot HeapId Family Owner) (e : Exposure TaggedId)
    (entry : (kind : Kind) × Nat × Option (Binding kind)) : Except Error (RootRow (Ref HeapId)) := do
  let ⟨kind, slot, binding⟩ := entry
  let root ← (observeRoot e g.resources.objectHistory binding).mapError .publicHandle
  return ⟨kind, slot, ← traverseRoot (requirePointer g e) root⟩

/-- The pointer route reads lifecycle phases from the Handle history and checks
each visible connection edge in the concrete snapshot. -/
@[expose] def projectPointers [DecidableEq HeapId] (g : Snapshot HeapId Family Owner)
    (e : Exposure TaggedId) (roots : PublicHandle.Roots) : Except Error (Graph (Ref HeapId)) := do
  let rows ← e.names.mapM (pointerRow g e)
  let slots ← roots.mapM (pointerRoot g e)
  return ⟨rows.filterMap id, slots⟩

variable (nameOf : NameLookup HeapId)

@[expose] def requireName {kind : Kind} (pointer : Ref HeapId kind) : Except Error (PublicId kind) := do
  let some name := nameOf kind pointer | throw .unnamedPointer
  return name

@[expose] def idRow (row : NodeRow (Ref HeapId)) : Except Error (NodeRow PublicId) := do
  let ⟨kind, pointer, node⟩ := row
  return ⟨kind, ← requireName nameOf pointer, ← traverseNode (fun _ => requireName nameOf) node⟩

@[expose] def idRoot (row : RootRow (Ref HeapId)) : Except Error (RootRow PublicId) := do
  let ⟨kind, slot, root⟩ := row
  return ⟨kind, slot, ← traverseRoot (requireName nameOf) root⟩

/-- Relabel a public pointer graph with opaque IDs. The lookup is scoped to one
observer. Roles, null slots, tombstones and schema edges are preserved. -/
@[expose] def toIds (graph : Graph (Ref HeapId)) : Except Error (Graph PublicId) := do
  let nodes ← graph.nodes.mapM (idRow nameOf)
  let roots ← graph.roots.mapM (idRoot nameOf)
  return ⟨nodes, roots⟩

/-- Name lookup reflects exactly the resident publications. Retired names have
no pointer input, even at an address subsequently used by another lifetime. -/
@[expose] def Reflects (g : Snapshot HeapId Family Owner) (e : Exposure TaggedId) : Prop :=
  ∀ {kind} (pointer : Ref HeapId kind) (name : PublicId kind),
    nameOf kind pointer = some name ↔ publishedPointer g e name = some pointer

/-- Local obligations at the public boundary of one snapshot.
The internal representation also describes objects, fields and roots that
this interface never observes. -/
structure Corresponds (g : Snapshot HeapId Family Owner) (e : Exposure TaggedId)
    (nameOf : NameLookup HeapId) : Prop where
  publication : Reflects nameOf g e
  resident : ∀ {kind} (name : PublicId kind) {key object},
    e.lifetime name = some key →
    g.resources.objectHistory.lookup key = some (.present object) →
    object.kind = kind.objectKind →
    ∃ id : LocalId kind.objectKind, id.tagged = key ∧ (g.pointerTo id).isSome
  field : ∀ {kind} (name : PublicId kind) (id : LocalId kind.objectKind)
    {node : PublicHandle.Node PublicId kind},
    e.lifetime name = some id.tagged →
    readNode g.resources.objectHistory (e.nameFor .db) kind id.tagged = .ok (some node) →
    ∀ (field : Field kind.objectKind .connection) {target},
      connectionName node field = some target →
      ∃ pointer, publishedPointer g e target = some (Ref.ofPointer pointer) ∧
        g.follow id field = some (some pointer)

end Silmaril.Machine.SQLite.PublicHandle.PointerProjection
