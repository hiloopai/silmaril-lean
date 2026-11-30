module

import Batteries.Data.Except
import Silmaril.Machine.SQLite.GlobalState.Thms
import Silmaril.Machine.SQLite.Storage.ObjectRead.Thms
meta import Silmaril.Machine.SQLite.Storage.ObjectRead.Defs
meta import Silmaril.Machine.SQLite.Storage.Defs
meta import Silmaril.Machine.SQLite.TrackB.Read.Defs

namespace Silmaril.Machine.SQLite.Storage.ObjectRead.Checks

open GlobalState ObjectGraph SqliteVfs
open Silmaril.Formats.Sqlite

private abbrev Fixture := Snapshot Nat Unit Unit

private def btree : LocalId .btree := ⟨1⟩
private def ids : ReadIds := ⟨⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩⟩
private def slot : BufferedPageSlot := ⟨7⟩
private def otherOwner : LocalId .pageCache := ⟨8⟩
private def opened : VFS.Opened := ⟨"selected.db", ⟨10⟩⟩
private def descriptor : DescriptorId := ⟨11⟩
private def identity : FileId := ⟨12⟩

private def scope : Allocator.Scope Unit Unit := ⟨(), (), 256, by decide⟩
private def block := scope.block 128 256 (by decide) (by decide)

private def empty : Fixture :=
  { resources := Allocator.State.writeAllocation ⟨History.empty, ∅⟩ 20 (.live block)
    fields := IndexedStore.empty
    addressLimit := 4096
    heapBases := (∅ : Std.ExtHashMap Nat Address).insert 20 ⟨1024⟩
    staticStorage := ((∅ : Std.ExtHashMap Nat ObjectGraph.Storage).insert 0 ⟨⟨128⟩, 64⟩).insert
      1 ⟨⟨256⟩, 32⟩
    locations := ∅
    roots := ⟨[], [ids.registryHead, ids.vfs]⟩ }

private def insertNode (g : Fixture) {kind : ObjectKind} (id : LocalId kind)
    (fields : LocalFields kind) (payload : Handle.Payload TaggedId Unit LocalFields kind)
    (allocation : AllocationId Nat) (offset : Nat) : Fixture :=
  { g with
    fields := g.fields.insert id fields
    resources := { g.resources with objectHistory :=
      g.resources.objectHistory.insert id.tagged (.present ⟨kind, .live, payload⟩) }
    locations := g.locations.insert id.tagged ⟨allocation, offset, 16, 8⟩ }

private def graph : Fixture :=
  let tree : LocalFields .btree := ⟨⟨0⟩, ⟨ids.pager, none⟩, 0⟩
  let pager : LocalFields .pager := ⟨ids.vfs, ids.cache, ids.file, ⟨9⟩, ⟨10⟩, none, 512⟩
  let file : LocalFields .file := ⟨some opened.path, some .readOnly⟩
  let pcache : LocalFields .pageCache := ⟨∅, none, none⟩
  let vfs : LocalFields .vfs := ⟨"selected", 16, 512⟩
  let root : LocalFields .vfs := ⟨"default", 16, 512⟩
  empty
    |> (insertNode · ids.pager pager pager (.heap 20) 0)
    |> (insertNode · ids.cache pcache pcache (.heap 20) 16)
    |> (insertNode · ids.file file file (.heap 20) 32)
    |> (insertNode · btree tree tree (.heap 20) 80)
    |> (insertNode · ids.vfs vfs vfs (.static 0) 0)
    |> (insertNode · ids.registryHead root root (.static 1) 0)

private def pointers : ReadPointers Nat :=
  ⟨⟨.heap 20, 80, ⟨1104⟩⟩, ⟨.heap 20, 0, ⟨1024⟩⟩, ⟨.heap 20, 32, ⟨1056⟩⟩,
    ⟨.heap 20, 16, ⟨1040⟩⟩, ⟨.static 0, 0, ⟨128⟩⟩, ⟨.static 1, 0, ⟨256⟩⟩⟩

private def registryKinds :=
  (ObjectStore.empty : ObjectStore TaggedId).insert ids.registryHead.tagged .vfs

private def registry : VfsRoots registryKinds :=
  ⟨[⟨ids.registryHead.tagged, ObjectStore.lookup_insert_self _ _ _⟩], by simp⟩

private def os (bytes : Bytes) : OsState :=
  ⟨fun path => if path = opened.path then some identity else none,
    fun fd => if fd = descriptor then some identity else none,
    fun id => if id = identity then some bytes else none⟩

private def handles : OpenFiles := fun file =>
  if file = ids.file then some ⟨ids.vfs, opened, .readOnly, descriptor⟩ else none

private def grants : ReadGrants :=
  ⟨fun fd file => decide (fd = descriptor ∧ file = identity),
    fun fd file => if fd = descriptor ∧ file = identity then some .shared else none⟩

private def cache : CacheState := fun owner _ =>
  if owner = ids.cache ∨ owner = otherOwner then some .vacant else none

private def snapshot : WriteProfile.Snapshot := ⟨[⟨23, 91⟩, ⟨42, 7⟩], by decide⟩

-- The graph picks the targets. Both runs use the descriptor-backed page 2
-- and the checked Pager's cache owner; the first call starts with a vacancy.
#guard
  (do
    let targets ← select graph btree pointers
    let source ← (WriteProfile.Image.encode snapshot).toOption
    let os := os source.toList
    let read ← readForPager graph.fields handles os grants targets.pager
    let bytes ← os.descriptorBytes descriptor
    let address := read.binding.key 2 read.main.pageSize
    let page := address.page
    let slice := readBytes bytes 512 512
    let installed := cache.installClean targets.cache slot address slice
    let backing := readOnly 1024
    let cold := TrackB.Read.run backing read.binding.file (cache.readView targets.cache read.binding)
      slot.index page 23
    let hit := PageRead.Acquire.acquire backing cold.file cold.cache slot.index page
    let warm := TrackB.Read.run backing cold.file cold.cache slot.index page 23
    let coldRead := match cold.exchanges with
      | [⟨.read handle offset count, .ok reply⟩] =>
        handle == opened.handle && offset == 512 && count == 512 && reply == slice
      | _ => false
    return decide (targets = ids) && read.binding.openFile == targets.file &&
      read.binding.entry.vfs == targets.vfs &&
      defaultVfs registry == some targets.registryHead && targets.registryHead != targets.vfs &&
      page.offset == 512 && page.size == 512 && slice.length == 512 &&
      coldRead &&
      installed targets.cache slot == some (.resident address slice .clean) &&
      installed otherOwner slot == cache otherOwner slot &&
      cold.cache slot.index == some (.resident page slice) &&
      decide (hit.result = .ok slice) && hit.trace.isEmpty &&
      decide (cold.result = .ok (some (.integer 91))) && decide (warm.result = cold.result) &&
      warm.exchanges.isEmpty && cold.file == read.binding.file && warm.file == cold.file
    : Option Bool).getD false

#guard (select graph btree { pointers with file := { pointers.file with address := ⟨1024⟩ } }).isNone

#print axioms select_spec
#print axioms registry_default
#print axioms vfs_eq_registryHead_iff
#print axioms read_binding
#print axioms named_cold_warm

end Silmaril.Machine.SQLite.Storage.ObjectRead.Checks
