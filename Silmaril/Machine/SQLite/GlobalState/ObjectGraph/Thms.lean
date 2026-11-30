module

public import Silmaril.Machine.SQLite.GlobalState.ObjectGraph.Defs
import Silmaril.Proofs.Machine.SQLite.GlobalState.ObjectGraph.Laws

public section

namespace Silmaril.Machine.SQLite.GlobalState.ObjectGraph.Snapshot

variable {HeapId Family Owner : Type} [BEq HeapId] [Hashable HeapId] [LawfulBEq HeapId]
variable {g : Snapshot HeapId Family Owner} {kind : ObjectKind} {id : LocalId kind}

/-- Storage returned by lookup fits within the modeled address space. -/
theorem storage_within {allocation : AllocationId HeapId} {block : Storage}
    (found : g.storage allocation = some block) : block.Within g.addressLimit :=
  Proofs.Machine.SQLite.GlobalState.ObjectGraph.storage_within found

/-- Node lookup identifies the exact typed fields, history entry and bounded location. -/
theorem node_iff {n : Node HeapId kind} :
    g.node id = some n ↔
      g.fields.lookup id = some n.fields ∧
      (∃ entry, g.resources.objectHistory.lookup id.tagged =
        some (.present ⟨kind, n.state, entry⟩)) ∧
      g.locations.get? id.tagged = some n.location ∧
      g.storage n.location.allocation = some n.storage ∧ n.location.Fits n.storage :=
  Proofs.Machine.SQLite.GlobalState.ObjectGraph.node_iff

/-- A node's address is nonzero and aligned, and its whole extent fits in the address space. -/
theorem node_address {n : Node HeapId kind} (found : g.node id = some n) :
    0 < n.pointer.address.value ∧ n.pointer.address.value + n.location.size ≤ g.addressLimit ∧
    n.pointer.address.value % n.location.alignment = 0 :=
  Proofs.Machine.SQLite.GlobalState.ObjectGraph.node_address found

/-- One node lookup recovers the typed flat payload, resource state and erased kind. -/
theorem node_observations {n : Node HeapId kind} (found : g.node id = some n) :
    g.fields.toFlat.get? id.tagged = some n.fields ∧
    g.resources.toObjects.toStates.lookup id.tagged = some ⟨kind, n.state, ()⟩ ∧
    g.fields.erasePayloads.lookup id.tagged = some kind :=
  Proofs.Machine.SQLite.GlobalState.ObjectGraph.node_observations found

/-- A tombstoned object cannot resolve, even with a leftover placement. -/
theorem not_resolves_retired_object {pointer : Pointer HeapId kind} {retiredKind : ObjectKind}
    (retired : g.resources.objectHistory.lookup id.tagged = some (.freed retiredKind)) :
    ¬ g.Resolves pointer id :=
  Proofs.Machine.SQLite.GlobalState.ObjectGraph.not_resolves_retired_object retired

/-- A pointer with retired provenance cannot resolve at any object ID. -/
theorem not_resolves_retired_allocation {pointer : Pointer HeapId kind} {heapId : HeapId}
    (provenance : pointer.allocation = .heap heapId)
    (retired : g.resources.lookupAllocation heapId = some (.freed ())) :
    ¬ g.Resolves pointer id :=
  Proofs.Machine.SQLite.GlobalState.ObjectGraph.not_resolves_retired_allocation provenance retired

/-- Within a represented snapshot, a machine address names at most one tracked object. -/
theorem node_address_unique (rep : g.Represents) {otherKind : ObjectKind}
    {other : LocalId otherKind} {a : Node HeapId kind} {b : Node HeapId otherKind}
    (first : g.node id = some a) (second : g.node other = some b)
    (same : a.pointer.address = b.pointer.address) : id.tagged = other.tagged :=
  Proofs.Machine.SQLite.GlobalState.ObjectGraph.node_address_unique rep first second same

/-- Aliased pointers of the same kind resolve to the same object. -/
theorem resolves_unique (rep : g.Represents) {pointer : Pointer HeapId kind}
    {other : LocalId kind} (first : g.Resolves pointer id) (second : g.Resolves pointer other) :
    id = other :=
  Proofs.Machine.SQLite.GlobalState.ObjectGraph.resolves_unique rep first second

/-- A concrete edge recovers the flat source payload and the target's erased kind. -/
theorem edge_observations {target : ObjectKind} {field : Field kind target}
    {sourcePointer : Pointer HeapId kind} {targetPointer : Pointer HeapId target}
    (edge : g.Edge id field sourcePointer (some targetPointer)) :
    ∃ targetId, g.Resolves targetPointer targetId ∧
      ∃ fields, g.fields.toFlat.get? id.tagged = some fields ∧
        field.read fields = some (some targetId) ∧
        g.fields.erasePayloads.lookup targetId.tagged = some target :=
  Proofs.Machine.SQLite.GlobalState.ObjectGraph.edge_observations edge

/-- Every selected logical slot in a represented snapshot has its concrete edge. -/
theorem edge_of_field (rep : g.Represents) {target : ObjectKind} {field : Field kind target}
    {fields : LocalFields kind} {slot : Option (LocalId target)}
    (lookup : g.fields.lookup id = some fields) (read : field.read fields = some slot) :
    ∃ sourcePointer targetPointer, g.Edge id field sourcePointer targetPointer ∧
      g.reference slot = some targetPointer :=
  Proofs.Machine.SQLite.GlobalState.ObjectGraph.edge_of_field rep lookup read

/-- The graph's registry order supplies the landed Handle default-borrow premise. -/
theorem registered (rep : g.Represents) :
    Silmaril.Machine.SQLite.Handle.Registered (g.roots.vfs.map LocalId.tagged) g.resources.objectHistory :=
  Proofs.Machine.SQLite.GlobalState.ObjectGraph.registered rep

end Silmaril.Machine.SQLite.GlobalState.ObjectGraph.Snapshot
