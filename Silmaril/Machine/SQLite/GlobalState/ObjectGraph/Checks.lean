module

import Silmaril.Machine.SQLite.GlobalState.ObjectGraph
import Silmaril.Machine.SQLite.Allocator.Thms
import Std.Data.ExtHashMap.Lemmas

namespace Silmaril.Machine.SQLite.GlobalState.ObjectGraph.Checks

private abbrev Fixture := Snapshot Nat Unit Unit
private abbrev Payload := Handle.Payload TaggedId Unit LocalFields

private def empty : Fixture :=
  { resources := ⟨History.empty, ∅⟩
    fields := IndexedStore.empty
    addressLimit := 4096
    heapBases := ∅
    staticStorage := ∅
    locations := ∅
    roots := ⟨[], []⟩ }

private def add (g : Fixture) {kind : ObjectKind} (id : LocalId kind)
    (fields : LocalFields kind) (entry : Payload kind) (location : Location Nat)
    (state : PresentState := .live) : Fixture :=
  { g with
    fields := g.fields.insert id fields
    resources := { g.resources with
      objectHistory := g.resources.objectHistory.insert id.tagged (.present ⟨kind, state, entry⟩) }
    locations := g.locations.insert id.tagged location }

private def scope : Allocator.Scope Unit Unit := ⟨(), (), 256, by decide⟩
private def usable := scope.block 128 256 (by decide) (by decide)

private def connection : LocalId .connection := ⟨0⟩
private def replacement : LocalId .connection := ⟨1⟩
private def vfs : LocalId .vfs := ⟨0⟩
private def pager : LocalId .pager := ⟨0⟩
private def cache : LocalId .pageCache := ⟨0⟩
private def mainFile : LocalId .file := ⟨0⟩
private def subjournal : LocalId .file := ⟨1⟩
private def journal : LocalId .file := ⟨2⟩

private def vfsFields : LocalFields .vfs := ⟨"fixture", 16, 512⟩
private def pagerFields : LocalFields .pager := ⟨vfs, cache, mainFile, journal, subjournal, none, 4096⟩
private def dbFields : LocalFields .connection := ⟨some vfs, none, []⟩
private def owner : Payload .connection := ⟨(), .ready⟩
private def unopened : LocalFields .file := ⟨none, none⟩
private def pageCache : LocalFields .pageCache := ⟨∅, none, none⟩

private def before : Fixture :=
  { empty with
    resources := (empty.resources.writeAllocation 10 (.live usable)).writeAllocation 20 (.live usable)
    heapBases := ((∅ : Std.ExtHashMap Nat Address).insert 10 ⟨1024⟩).insert 20 ⟨2048⟩
    staticStorage := (∅ : Std.ExtHashMap Nat Storage).insert 0 ⟨⟨128⟩, 32⟩
    roots := ⟨[⟨.connection, rfl, some connection⟩, ⟨.statement, rfl, none⟩], [vfs]⟩ }

private def graph : Fixture :=
  before
    |> (add · vfs vfsFields vfsFields ⟨.static 0, 0, 32, 8⟩)
    |> (add · connection dbFields owner ⟨.heap 10, 0, 32, 8⟩ .zombie)
    |> (add · pager pagerFields pagerFields ⟨.heap 20, 0, 32, 8⟩)
    |> (add · cache pageCache pageCache ⟨.heap 20, 32, 16, 8⟩)
    |> (add · mainFile unopened unopened ⟨.heap 20, 48, 16, 8⟩)
    |> (add · subjournal unopened unopened ⟨.heap 20, 64, 24, 8⟩)
    |> (add · journal unopened unopened ⟨.heap 20, 88, 24, 8⟩)

private def dbPointer : Pointer Nat .connection := ⟨.heap 10, 0, ⟨1024⟩⟩
private def vfsPointer : Pointer Nat .vfs := ⟨.static 0, 0, ⟨128⟩⟩
private def pagerPointer : Pointer Nat .pager := ⟨.heap 20, 0, ⟨2048⟩⟩
private def cachePointer : Pointer Nat .pageCache := ⟨.heap 20, 32, ⟨2080⟩⟩
private def mainPointer : Pointer Nat .file := ⟨.heap 20, 48, ⟨2096⟩⟩

-- Compute the finite lookups using the stores' public insertion laws.
local macro "hash_lookup" : tactic => `(tactic|
  simp (disch := decide) only [graph, before, empty, add, AllocatorStore.objectHistory, History.lookup, History.empty,
    Allocator.State.lookupAllocation, Allocator.State.writeAllocation, AllocationHistory.lookup,
    Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty, Std.ExtHashMap.getElem?_insert,
    beq_iff_eq, ite_eq_left, ite_eq_right])

private theorem dbInHistory :
    graph.resources.objectHistory.lookup connection.tagged = some (.present ⟨.connection, .zombie, owner⟩) := by
  hash_lookup

private def retired : Fixture :=
  { graph with
    resources := { (graph.resources.writeAllocation 10 (.freed ())) with
      objectHistory := graph.resources.objectHistory.free connection.tagged dbInHistory } }

private def reused : Fixture :=
  { retired with
    resources := retired.resources.writeAllocation 11 (.live usable)
    heapBases := retired.heapBases.insert 11 ⟨1024⟩
    fields := retired.fields.erase connection
    roots := ⟨[⟨.connection, rfl, some replacement⟩], [vfs]⟩ }
  |> (add · replacement dbFields owner ⟨.heap 11, 0, 32, 8⟩)

private def dbNode : Node Nat .connection := ⟨⟨.heap 10, 0, 32, 8⟩, ⟨⟨1024⟩, 256⟩, .zombie, dbFields⟩
private def vfsNode : Node Nat .vfs := ⟨⟨.static 0, 0, 32, 8⟩, ⟨⟨128⟩, 32⟩, .live, vfsFields⟩
private def pagerNode : Node Nat .pager :=
  ⟨⟨.heap 20, 0, 32, 8⟩, ⟨⟨2048⟩, 256⟩, .live, pagerFields⟩
private def cacheNode : Node Nat .pageCache :=
  ⟨⟨.heap 20, 32, 16, 8⟩, ⟨⟨2048⟩, 256⟩, .live, pageCache⟩
private def fileNode (offset extent : Nat) : Node Nat .file :=
  ⟨⟨.heap 20, offset, extent, 8⟩, ⟨⟨2048⟩, 256⟩, .live, unopened⟩

private theorem dbStorage : graph.storage (.heap 10) = some ⟨⟨1024⟩, 256⟩ := by
  have block : graph.resources.lookupAllocation 10 = some (.live usable) := by hash_lookup
  have base : graph.heapBases.get? 10 = some ⟨1024⟩ := by hash_lookup
  simp only [Snapshot.storage, block, base]
  rfl

local macro "node_lookup" entry:term : tactic => `(tactic| (
  apply Snapshot.node_iff.mpr;
  refine ⟨?_, ⟨$entry, ?_⟩, ?_, ?_, ?_⟩
  · simp (disch := decide) only [graph, add, dbNode, vfsNode, pagerNode, cacheNode, fileNode,
      IndexedStore.lookup_insert_self, IndexedStore.lookup_insert_of_ne]
  · hash_lookup <;> rfl
  · hash_lookup <;> rfl
  · first
    | exact dbStorage
    | simp [graph, before, empty, add, Snapshot.storage, Storage.Within, vfsNode, pagerNode,
        cacheNode, fileNode, usable, Allocator.Scope.block, Allocator.State.lookupAllocation,
        Allocator.State.writeAllocation, AllocationHistory.lookup]
  · decide))

private theorem dbAt : graph.node connection = some dbNode := by node_lookup owner
private theorem vfsAt : graph.node vfs = some vfsNode := by node_lookup vfsFields
private theorem pagerAt : graph.node pager = some pagerNode := by node_lookup pagerFields
private theorem cacheAt : graph.node cache = some cacheNode := by node_lookup pageCache
private theorem mainAt : graph.node mainFile = some (fileNode 48 16) := by node_lookup unopened
private theorem subjournalAt : graph.node subjournal = some (fileNode 64 24) := by node_lookup unopened
private theorem journalAt : graph.node journal = some (fileNode 88 24) := by node_lookup unopened

-- An unopened file slot still has resident storage.
example : graph.follow pager .pagerMainFile = some (some mainPointer) := by
  simp [Snapshot.follow, pagerAt, Field.read, pagerNode, pagerFields,
    Snapshot.reference, Snapshot.pointerTo, mainAt] <;> rfl
example : graph.follow pager .pagerCache = some (some cachePointer) := by
  simp [Snapshot.follow, pagerAt, Field.read, pagerNode, pagerFields,
    Snapshot.reference, Snapshot.pointerTo, cacheAt] <;> rfl
example : graph.PagerLayout pager pagerFields := by
  exact ⟨20, pagerNode, cacheNode, fileNode 48 16, fileNode 64 24, fileNode 88 24,
    pagerAt, cacheAt, mainAt, subjournalAt, journalAt, rfl, rfl, rfl, rfl, rfl, rfl,
    by decide, by decide, by decide, by decide⟩

-- The registry and two selected fields alias one static descriptor.
example : graph.vfsRoot = some (some vfsPointer) ∧
    graph.follow pager .pagerVfs = some (some vfsPointer) ∧
    graph.follow connection .connectionVfs = some (some vfsPointer) := by
  have registry : graph.roots.vfs.head? = some vfs := rfl
  simp [Snapshot.vfsRoot, registry, Snapshot.follow, pagerAt, dbAt, Field.read, pagerNode, dbNode,
    pagerFields, dbFields, Snapshot.reference, Snapshot.pointerTo, vfsAt] <;> rfl
example : graph.vfsNext 0 = some none := by
  have head : graph.roots.vfs[0]? = some vfs := rfl
  have tail : graph.roots.vfs[1]? = none := rfl
  simp [Snapshot.vfsNext, head, tail, vfsAt, Snapshot.reference]
example : graph.handleRoot 0 = some ⟨.connection, some dbPointer⟩ := by
  have slot : graph.roots.handles[0]? = some ⟨.connection, rfl, some connection⟩ := rfl
  simp [Snapshot.handleRoot, slot, Snapshot.reference, Snapshot.pointerTo, dbAt] <;> rfl
example : graph.handleRoot 1 = some ⟨.statement, none⟩ := rfl
example : graph.follow connection .firstStatement = some none := by
  simp [Snapshot.follow, dbAt, Field.read, dbNode, dbFields, Snapshot.reference]
example : graph.follow connection (.backend 0) = none := by
  simp [Snapshot.follow, dbAt, Field.read, dbNode, dbFields]

example : (graph.node connection).map Node.state = some .zombie := by simp [dbAt, dbNode]
example : graph.Resolves dbPointer connection := by
  simp [Snapshot.Resolves, Snapshot.pointerTo, dbAt] <;> rfl

-- Recover the existing flat payload and erased kind from a concrete edge.
example : ∃ id, graph.Resolves mainPointer id ∧
    ∃ fields, graph.fields.toFlat.get? pager.tagged = some fields ∧
      Field.read .pagerMainFile fields = some (some id) ∧
      graph.fields.erasePayloads.lookup id.tagged = some .file := by
  apply Snapshot.edge_observations (sourcePointer := pagerPointer)
  constructor
  · simp [Snapshot.Resolves, Snapshot.pointerTo, pagerAt] <;> rfl
  · simp [Snapshot.follow, pagerAt, Field.read, pagerNode, pagerFields,
      Snapshot.reference, Snapshot.pointerTo, mainAt] <;> rfl

-- The Pager address does not resolve as its main file, even in the same allocation.
example : ¬ graph.Resolves (⟨.heap 20, 0, ⟨2048⟩⟩ : Pointer Nat .file) mainFile := by
  simp [Snapshot.Resolves, Snapshot.pointerTo, mainAt, Node.pointer, fileNode]

private def editLocation (offset : Nat) : Fixture :=
  { graph with locations := graph.locations.insert mainFile.tagged ⟨.heap 20, offset, 16, 8⟩ }

private theorem badLocation {offset : Nat} (bad : ¬ (⟨.heap 20, offset, 16, 8⟩ : Location Nat).Fits
    ⟨⟨2048⟩, 256⟩) : (editLocation offset).node mainFile = none := by
  cases found : (editLocation offset).node mainFile with
  | none => rfl
  | some node =>
    obtain ⟨_, _, location, storage, fits⟩ := Snapshot.node_iff.mp found
    have loc : (editLocation offset).locations.get? mainFile.tagged = some ⟨.heap 20, offset, 16, 8⟩ := by
      simp [editLocation]
    have heap : (editLocation offset).storage (.heap 20) = some ⟨⟨2048⟩, 256⟩ :=
      (Snapshot.node_iff.mp mainAt).2.2.2.1
    rw [loc, Option.some.injEq] at location
    rw [← location, heap, Option.some.injEq] at storage
    rw [← location, ← storage] at fits
    exact (bad fits).elim

example : (editLocation 248).node mainFile = none := badLocation (by decide)
example : (editLocation 49).node mainFile = none := badLocation (by decide)
example : ({ graph with addressLimit := 2200 }).storage (.heap 20) = none := by
  simp [graph, before, empty, add, Snapshot.storage, Storage.Within, usable, Allocator.Scope.block,
    Allocator.State.lookupAllocation, Allocator.State.writeAllocation, AllocationHistory.lookup]

-- Release and allocate at the same address with a new allocation token.
example : Allocator.Step scope (.free (some 10)) graph.resources .freed
    (graph.resources.writeAllocation 10 (.freed ())) :=
  .freeLive (block := usable) ⟨by hash_lookup, rfl, rfl⟩

example : Allocator.Step scope (.malloc 128) retired.resources (.pointer (some 11))
    (retired.resources.writeAllocation 11 (.live usable)) := by
  refine .mallocSuccess (by decide) (by decide) (by decide) ?_
  change (graph.resources.writeAllocation 10 (.freed ())).lookupAllocation 11 = none
  hash_lookup

private def freshPointer : Pointer Nat .connection := ⟨.heap 11, 0, ⟨1024⟩⟩
private def freshNode : Node Nat .connection := ⟨⟨.heap 11, 0, 32, 8⟩, ⟨⟨1024⟩, 256⟩, .live, dbFields⟩

private theorem reusedAt : reused.node replacement = some freshNode := by
  apply Snapshot.node_iff.mpr
  refine ⟨?_, ⟨owner, ?_⟩, ?_, ?_, by decide⟩
  · simp [reused, add, freshNode]
  · simp [reused, add, History.lookup, freshNode]
  · simp [reused, add, freshNode]
  · simp [reused, retired, graph, before, empty, add, Snapshot.storage, Storage.Within, freshNode,
      usable, Allocator.Scope.block, Allocator.State.lookupAllocation,
      Allocator.State.writeAllocation, AllocationHistory.lookup]

private theorem retiredBinding : reused.resources.lookupAllocation 10 = some (.freed ()) := by
  change Allocator.State.lookupAllocation
    ((graph.resources.writeAllocation 10 (.freed ())).writeAllocation 11 (.live usable)) 10 = some (.freed ())
  hash_lookup

example : reused.Resolves freshPointer replacement ∧ dbPointer.address = freshPointer.address := by
  simp [Snapshot.Resolves, Snapshot.pointerTo, reusedAt] <;> exact ⟨rfl, rfl⟩
example : ¬ reused.Resolves dbPointer replacement :=
  Snapshot.not_resolves_retired_allocation (heapId := 10) rfl retiredBinding
example : ¬ reused.Resolves dbPointer connection := by
  apply Snapshot.not_resolves_retired_object (retiredKind := .connection)
  rw [show reused.resources.objectHistory =
    (graph.resources.objectHistory.free connection.tagged dbInHistory).insert replacement.tagged
      (.present ⟨.connection, .live, owner⟩) from rfl]
  simp (disch := decide) only [History.lookup, History.free, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_insert, beq_iff_eq, ite_eq_left, ite_eq_right]

#print axioms Snapshot.storage_within
#print axioms Snapshot.node_iff
#print axioms Snapshot.node_address
#print axioms Snapshot.node_observations
#print axioms Snapshot.not_resolves_retired_object
#print axioms Snapshot.not_resolves_retired_allocation
#print axioms Snapshot.node_address_unique
#print axioms Snapshot.resolves_unique
#print axioms Snapshot.edge_observations
#print axioms Snapshot.edge_of_field
#print axioms Snapshot.registered

end Silmaril.Machine.SQLite.GlobalState.ObjectGraph.Checks
