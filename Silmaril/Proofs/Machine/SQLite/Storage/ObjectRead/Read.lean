module

public import Silmaril.Machine.SQLite.Storage.ObjectRead.Defs
public import Silmaril.Machine.SQLite.Storage.Thms
import Silmaril.Machine.SQLite.GlobalState.ObjectGraph.Thms

public section

namespace Silmaril.Proofs.Machine.SQLite.Storage.ObjectRead

open Silmaril.Machine.SQLite
open Silmaril.Machine.SQLite.Storage
open Silmaril.Machine.SQLite.Storage.ObjectRead
open Silmaril.Machine.SQLite.GlobalState
open Silmaril.Machine.SQLite.GlobalState.ObjectGraph
open Silmaril.Machine.SqliteVfs
open Silmaril.Formats.Sqlite
open FileView.Admission.VdbeLeaf (btreeHeaderOffset)

variable {HeapId Family Owner : Type} [BEq HeapId] [Hashable HeapId] [LawfulBEq HeapId]
variable [DecidableEq HeapId] {g : Snapshot HeapId Family Owner}
variable {btree : LocalId .btree} {pointers : ReadPointers HeapId} {ids : ReadIds}

theorem select_spec (selected : select g btree pointers = some ids) :
    g.Resolves pointers.btree btree ∧ g.Resolves pointers.pager ids.pager ∧
    g.Resolves pointers.file ids.file ∧ g.Resolves pointers.cache ids.cache ∧
    g.Resolves pointers.vfs ids.vfs ∧ g.Resolves pointers.registryHead ids.registryHead ∧
    g.roots.vfs.head? = some ids.registryHead ∧
    (∃ tree : BtreeFields LocalId, g.fields.lookup btree = some tree ∧
      tree.content.pager = ids.pager) ∧
    ∃ pager : PagerFields LocalId, g.fields.lookup ids.pager = some pager ∧
      pager.mainFile = ids.file ∧ pager.cache = ids.cache ∧ pager.vfs = ids.vfs :=
by
  cases treeFound : g.node btree with
  | none => simp [select, treeFound] at selected
  | some tree =>
    cases pagerFound : g.node tree.fields.content.pager with
    | none => simp [select, Field.read, treeFound, pagerFound] at selected
    | some node =>
      cases headFound : g.roots.vfs.head? with
      | none => simp [select, Field.read, treeFound, headFound] at selected
      | some head =>
        simp only [select, treeFound, Field.read, pagerFound, headFound,
          Option.bind_eq_bind, Option.bind_some] at selected
        split at selected
        next checked =>
          obtain rfl := Option.some.inj selected
          obtain ⟨treePointer, pagerPointer, filePointer, cachePointer, vfsPointer, rootPointer⟩ := checked
          have treeResolves : g.Resolves pointers.btree btree := by
            simp [Snapshot.Resolves, Snapshot.pointerTo, treeFound, treePointer]
          have pagerResolves : g.Resolves pointers.pager tree.fields.content.pager := by
            simp [Snapshot.Resolves, Snapshot.pointerTo, pagerFound, pagerPointer]
          exact ⟨treeResolves, pagerResolves, filePointer, cachePointer, vfsPointer, rootPointer,
            rfl, ⟨tree.fields, (Snapshot.node_iff.mp treeFound).1, rfl⟩,
            ⟨node.fields, (Snapshot.node_iff.mp pagerFound).1, rfl, rfl, rfl⟩⟩
        next => contradiction

theorem registry_default (selected : select g btree pointers = some ids)
    {store : ObjectStore TaggedId} (roots : VfsRoots store)
    (head : roots.defaultVfs.map Subtype.val = g.roots.vfs.head?.map LocalId.tagged) :
    defaultVfs roots = some ids.registryHead :=
by
  apply (defaultVfs_eq_some roots ids.registryHead).2
  obtain ⟨_, _, _, _, _, _, root, _⟩ := select_spec selected
  rw [head, root]
  rfl

theorem vfs_eq_registryHead_iff (selected : select g btree pointers = some ids)
    (rep : g.Represents) : pointers.vfs = pointers.registryHead ↔ ids.vfs = ids.registryHead :=
by
  obtain ⟨_, _, _, _, vfs, root, _⟩ := select_spec selected
  constructor
  · intro same
    rw [← same] at root
    exact Snapshot.resolves_unique rep vfs root
  · intro same
    rw [same] at vfs
    exact Option.some.inj (vfs.symm.trans root)

theorem read_binding (selected : select g btree pointers = some ids)
    {handles : OpenFiles} {os : OsState} {grants : ReadGrants} {read : PagerRead}
    (binding : readForPager g.fields handles os grants ids.pager = some read) :
    read.cache = ids.cache ∧ read.binding.entry.vfs = ids.vfs ∧
      handles.resolveRead os grants ids.file = some read.binding :=
by
  obtain ⟨_, _, _, _, _, _, _, _, expected, lookup, file, cache, vfs⟩ := select_spec selected
  obtain ⟨pager, found, cacheId, vfsId, resolved, _⟩ := readForPager_spec binding
  rw [lookup] at found
  cases Option.some.inj found
  exact ⟨cacheId.symm.trans cache, vfsId.symm.trans vfs, file ▸ resolved⟩

theorem named_cold_warm (selected : select g btree pointers = some ids)
    {handles : OpenFiles} {os : OsState} {grants : ReadGrants} {read : PagerRead}
    (binding : readForPager g.fields handles os grants ids.pager = some read)
    (capacity : Nat) (cache : CacheState) (slot : BufferedPageSlot)
    (image : File.Image) (number : Nat) (view : File.View) (key : Int64) (table : Vdbe.Table)
    (pageSize : read.main.pageSize = image.header.pageSize)
    (snapshot : read.binding.bytes = image.source.toList) (found : image.page? number = some view)
    (range : ReadRange ((number - 1) * image.header.pageSize : Nat) image.header.pageSize)
    (vacant : cache ids.cache slot = some .vacant)
    (decoded : FileView.VdbeLeaf.table? view (btreeHeaderOffset number) = some table) :
    let address := read.binding.key number read.main.pageSize
    let read := read.binding
    let page := address.page
    let before := cache.readView ids.cache read
    let backing := readOnly capacity
    ∃ bytes row,
      let installed := cache.installClean ids.cache slot address bytes
      let after := installed.readView ids.cache read
      let cold : TrackA.Read.Outcome FileState :=
        ⟨.ok (TrackB.Read.project row), read.file, after, [⟨page.request, .ok bytes⟩]⟩
      os.descriptorBytes read.entry.descriptor = some read.bytes ∧
      bytes = readBytes read.bytes page.offset page.size ∧
      installed ids.cache slot = some (.resident address bytes .clean) ∧
      (∀ owner otherSlot, owner ≠ ids.cache ∨ otherSlot ≠ slot →
        installed owner otherSlot = cache owner otherSlot) ∧
      after = before.install slot.index page bytes ∧
      TrackB.Read.run backing read.file before slot.index page key = cold ∧
      PageRead.Acquire.acquire backing cold.file cold.cache slot.index page =
        ⟨.ok bytes, read.file, after, []⟩ ∧
      TrackB.Read.run backing cold.file cold.cache slot.index page key =
        ⟨cold.result, read.file, after, []⟩ :=
by
  dsimp only
  rw [pageSize]
  obtain ⟨_, _, resolved⟩ := read_binding selected binding
  obtain ⟨_, _, _, descriptor, backingBytes, _, _⟩ := OpenFiles.resolveRead_spec resolved
  have descriptorBytes : os.descriptorBytes read.binding.entry.descriptor = some read.binding.bytes := by
    simp [OsState.descriptorBytes, descriptor, backingBytes]
  obtain ⟨bytes, row, agrees, _, _, cold, warm, _⟩ := Storage.named_cold_warm resolved capacity
    cache ids.cache slot image number view key table snapshot found range vacant decoded
  let address := read.binding.key number image.header.pageSize
  have exactBytes : bytes = readBytes read.binding.bytes address.page.offset address.page.size := by
    obtain ⟨_, backing, foundBacking, _, copied⟩ := agrees
    have same := Option.some.inj (foundBacking.symm.trans backingBytes)
    simpa only [same] using copied
  let installed := cache.installClean ids.cache slot address bytes
  have resident : installed ids.cache slot = some (.resident address bytes .clean) :=
    CacheState.installClean_self _ _ _ _ _
  have hit := clean_hit resolved capacity installed ids.cache slot number image.header.pageSize
    resident agrees
  dsimp only at hit
  rw [← exactBytes] at hit
  exact ⟨bytes, row, descriptorBytes, exactBytes, resident,
    fun owner otherSlot different => CacheState.installClean_other cache ids.cache owner slot
      otherSlot address bytes different,
    CacheState.readView_installClean cache ids.cache slot read.binding number image.header.pageSize bytes,
    cold, hit, warm⟩

end Silmaril.Proofs.Machine.SQLite.Storage.ObjectRead
