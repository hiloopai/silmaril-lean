module

public import Silmaril.Machine.SQLite.GlobalState.ObjectGraph.Defs

public section

namespace Silmaril.Proofs.Machine.SQLite.GlobalState.ObjectGraph

open Silmaril.Machine.SQLite.GlobalState
open Silmaril.Machine.SQLite.GlobalState.ObjectGraph

variable {HeapId Family Owner : Type} [BEq HeapId] [Hashable HeapId] [LawfulBEq HeapId]
variable {g : Snapshot HeapId Family Owner} {kind : ObjectKind} {id : LocalId kind}

theorem storage_within {allocation : AllocationId HeapId} {block : Storage}
    (found : g.storage allocation = some block) : block.Within g.addressLimit := by
  unfold Snapshot.storage at found
  exact of_decide_eq_true (Option.filter_eq_some_iff.mp found).2

theorem node_iff {n : Node HeapId kind} :
    g.node id = some n ↔
      g.fields.lookup id = some n.fields ∧
      (∃ entry, g.resources.objectHistory.lookup id.tagged =
        some (.present ⟨kind, n.state, entry⟩)) ∧
      g.locations.get? id.tagged = some n.location ∧
      g.storage n.location.allocation = some n.storage ∧ n.location.Fits n.storage := by
  constructor
  · intro found
    revert found
    cases hf : g.fields.lookup id with
    | none => simp [Snapshot.node, hf]
    | some fields =>
      cases ho : g.resources.objectHistory.lookup id.tagged with
      | none => simp [Snapshot.node, hf, ho]
      | some entry =>
        cases entry with
        | freed => simp [Snapshot.node, hf, ho]
        | present object =>
          cases hl : g.locations.get? id.tagged with
          | none => simp [Snapshot.node, hf, ho, hl]
          | some loc =>
            cases hs : g.storage loc.allocation with
            | none => simp [Snapshot.node, hf, ho, hl, hs]
            | some storage =>
              by_cases valid : object.kind = kind ∧ loc.Fits storage
              · intro found
                have eq : (⟨loc, storage, object.state, fields⟩ : Node HeapId kind) = n := by
                  simpa [Snapshot.node, hf, ho, hl, hs, valid] using found
                subst n
                obtain ⟨objectKind, state, payload⟩ := object
                obtain ⟨rfl, fits⟩ := valid
                exact ⟨rfl, ⟨payload, rfl⟩, rfl, hs, fits⟩
              · simp [Snapshot.node, hf, ho, hl, hs, valid]
  · rintro ⟨fields, ⟨entry, present⟩, loc, storage, fits⟩
    simp [Snapshot.node, fields, present, loc, storage, fits]

theorem node_address {n : Node HeapId kind} (found : g.node id = some n) :
    0 < n.pointer.address.value ∧ n.pointer.address.value + n.location.size ≤ g.addressLimit ∧
    n.pointer.address.value % n.location.alignment = 0 := by
  obtain ⟨_, _, _, storage, fits⟩ := node_iff.mp found
  obtain ⟨basePositive, _, storageEnd⟩ := storage_within storage
  obtain ⟨_, objectEnd, _, aligned⟩ := fits
  change 0 < n.storage.base.value + n.location.offset ∧
    (n.storage.base.value + n.location.offset) + n.location.size ≤ g.addressLimit ∧ _
  exact ⟨by omega, by omega, aligned⟩

theorem node_observations {n : Node HeapId kind} (found : g.node id = some n) :
    g.fields.toFlat.get? id.tagged = some n.fields ∧
    g.resources.toObjects.toStates.lookup id.tagged = some ⟨kind, n.state, ()⟩ ∧
    g.fields.erasePayloads.lookup id.tagged = some kind := by
  obtain ⟨fields, ⟨entry, present⟩, _, _, _⟩ := node_iff.mp found
  constructor
  · rw [IndexedStore.lookup_toFlat]
    exact fields
  constructor
  · rw [Objects.toStates, Objects.lookup_map, AllocatorStore.toObjects,
      History.lookup_toObjects, present]
    rfl
  · rw [IndexedStore.lookup_erasePayloads, show g.fields.lookup id.tagged.localId = some n.fields
      from fields]
    rfl

theorem not_resolves_retired_object {pointer : Pointer HeapId kind} {retiredKind : ObjectKind}
    (retired : g.resources.objectHistory.lookup id.tagged = some (.freed retiredKind)) :
    ¬ g.Resolves pointer id := by
  intro resolves
  obtain ⟨node, found, _⟩ := Option.map_eq_some_iff.mp resolves
  obtain ⟨_, ⟨entry, present⟩, _, _, _⟩ := node_iff.mp found
  rw [retired] at present
  cases present

theorem not_resolves_retired_allocation {pointer : Pointer HeapId kind} {heapId : HeapId}
    (provenance : pointer.allocation = .heap heapId)
    (retired : g.resources.lookupAllocation heapId = some (.freed ())) :
    ¬ g.Resolves pointer id := by
  intro resolves
  obtain ⟨node, found, rfl⟩ := Option.map_eq_some_iff.mp resolves
  obtain ⟨_, _, _, storage, _⟩ := node_iff.mp found
  change node.location.allocation = .heap heapId at provenance
  simp [Snapshot.storage, provenance, retired] at storage

theorem node_address_unique (rep : g.Represents) {otherKind : ObjectKind}
    {other : LocalId otherKind} {a : Node HeapId kind} {b : Node HeapId otherKind}
    (first : g.node id = some a) (second : g.node other = some b)
    (same : a.pointer.address = b.pointer.address) : id.tagged = other.tagged := by
  apply Classical.byContradiction
  intro different
  obtain ⟨_, _, _, aStorage, aFits⟩ := node_iff.mp first
  obtain ⟨_, _, _, bStorage, bFits⟩ := node_iff.mp second
  have address := congrArg Address.value same
  change a.storage.base.value + a.location.offset = b.storage.base.value + b.location.offset at address
  obtain ⟨aPositive, aEnd, _⟩ := aFits
  obtain ⟨bPositive, bEnd, _⟩ := bFits
  by_cases provenance : a.location.allocation = b.location.allocation
  · have disjoint := rep.objectsDisjoint different first second provenance
    rw [provenance, bStorage, Option.some.injEq] at aStorage
    rw [aStorage] at address
    unfold DisjointRanges at disjoint
    omega
  · have disjoint := rep.storageDisjoint provenance aStorage bStorage
    unfold DisjointRanges at disjoint
    omega

theorem resolves_unique (rep : g.Represents) {pointer : Pointer HeapId kind}
    {other : LocalId kind} (first : g.Resolves pointer id) (second : g.Resolves pointer other) :
    id = other := by
  obtain ⟨_, ha, pa⟩ := Option.map_eq_some_iff.mp first
  obtain ⟨_, hb, pb⟩ := Option.map_eq_some_iff.mp second
  exact congrArg LocalId.mk (congrArg TaggedId.slot
    (node_address_unique rep ha hb (congrArg Pointer.address (pa.trans pb.symm))))

theorem edge_observations {target : ObjectKind} {field : Field kind target}
    {sourcePointer : Pointer HeapId kind} {targetPointer : Pointer HeapId target}
    (edge : g.Edge id field sourcePointer (some targetPointer)) :
    ∃ targetId, g.Resolves targetPointer targetId ∧
      ∃ fields, g.fields.toFlat.get? id.tagged = some fields ∧
        field.read fields = some (some targetId) ∧
        g.fields.erasePayloads.lookup targetId.tagged = some target := by
  obtain ⟨sourceNode, sourceFound, _⟩ := Option.map_eq_some_iff.mp edge.1
  have followed := edge.2
  simp only [Snapshot.follow, sourceFound] at followed
  change (field.read sourceNode.fields).bind g.reference = some (some targetPointer) at followed
  obtain ⟨slot, readSlot, ref⟩ := Option.bind_eq_some_iff.mp followed
  cases slot with
  | none => simp [Snapshot.reference] at ref
  | some targetId =>
    obtain ⟨_, resolves, eq⟩ := Option.map_eq_some_iff.mp ref
    cases eq
    obtain ⟨_, targetNode, _⟩ := Option.map_eq_some_iff.mp resolves
    exact ⟨targetId, resolves, sourceNode.fields, (node_observations sourceFound).1, readSlot,
      (node_observations targetNode).2.2⟩

theorem edge_of_field (rep : g.Represents) {target : ObjectKind} {field : Field kind target}
    {fields : LocalFields kind} {slot : Option (LocalId target)}
    (lookup : g.fields.lookup id = some fields) (read : field.read fields = some slot) :
    ∃ sourcePointer targetPointer, g.Edge id field sourcePointer targetPointer ∧
      g.reference slot = some targetPointer := by
  have hasSource : (g.node id).isSome := rep.fieldDomain id.tagged (Option.isSome_of_eq_some lookup)
  obtain ⟨source, found⟩ := Option.isSome_iff_exists.mp hasSource
  have exactFields := (node_iff.mp found).1
  rw [lookup, Option.some.injEq] at exactFields
  have ref : (g.reference slot).isSome := by
    cases slot with
    | none => rfl
    | some targetId =>
      obtain ⟨targetNode, targetFound⟩ := Option.isSome_iff_exists.mp
        (rep.targetsPresent field lookup read)
      simp [Snapshot.reference, Snapshot.pointerTo, targetFound]
  obtain ⟨targetPointer, targetFound⟩ := Option.isSome_iff_exists.mp ref
  refine ⟨source.pointer, targetPointer, ⟨?_, ?_⟩, targetFound⟩
  · simp [Snapshot.Resolves, Snapshot.pointerTo, found]
  · simp [Snapshot.follow, found, ← exactFields, read, targetFound]

/-- The graph's root order supplies the landed Handle read-only registry premise. -/
theorem registered (rep : g.Represents) :
    Silmaril.Machine.SQLite.Handle.Registered (g.roots.vfs.map LocalId.tagged) g.resources.objectHistory := by
  refine ⟨List.pairwise_map.mpr (rep.vfsNodup.imp ?_), ?_⟩
  · intro a b different same
    exact different (congrArg LocalId.mk (congrArg TaggedId.slot same))
  · intro id member
    obtain ⟨localId, registered, rfl⟩ := List.mem_map.mp member
    obtain ⟨node, found, live⟩ := rep.vfsPresent localId registered
    obtain ⟨_, ⟨payload, present⟩, _, _, _⟩ := node_iff.mp found
    exact ⟨payload, live ▸ present⟩

end Silmaril.Proofs.Machine.SQLite.GlobalState.ObjectGraph
