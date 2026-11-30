module

public import Silmaril.Machine.SQLite.Storage.ObjectRead.Defs
public import Silmaril.Machine.SQLite.Storage.Thms
import Silmaril.Proofs.Machine.SQLite.Storage.ObjectRead.Read

public section

namespace Silmaril.Machine.SQLite.Storage.ObjectRead

open Silmaril.Machine.SQLite
open Silmaril.Machine.SQLite.Storage
open Silmaril.Machine.SQLite.GlobalState
open Silmaril.Machine.SQLite.GlobalState.ObjectGraph
open Silmaril.Machine.SqliteVfs
open Silmaril.Formats.Sqlite
open FileView.Admission.VdbeLeaf (btreeHeaderOffset)

variable {HeapId Family Owner : Type} [BEq HeapId] [Hashable HeapId] [LawfulBEq HeapId]
variable [DecidableEq HeapId] {g : Snapshot HeapId Family Owner}
variable {btree : LocalId .btree} {pointers : ReadPointers HeapId} {ids : ReadIds}

/-- Successful selection resolves every pointer and recovers the exact Pager
payload used by the indexed storage check. -/
theorem select_spec (selected : select g btree pointers = some ids) :
    g.Resolves pointers.btree btree ∧ g.Resolves pointers.pager ids.pager ∧
    g.Resolves pointers.file ids.file ∧ g.Resolves pointers.cache ids.cache ∧
    g.Resolves pointers.vfs ids.vfs ∧ g.Resolves pointers.registryHead ids.registryHead ∧
    g.roots.vfs.head? = some ids.registryHead ∧
    (∃ tree : BtreeFields LocalId, g.fields.lookup btree = some tree ∧
      tree.content.pager = ids.pager) ∧
    ∃ pager : PagerFields LocalId, g.fields.lookup ids.pager = some pager ∧
      pager.mainFile = ids.file ∧ pager.cache = ids.cache ∧ pager.vfs = ids.vfs :=
  Proofs.Machine.SQLite.Storage.ObjectRead.select_spec selected

/-- Only the first registry entry is needed to connect the concrete root to
Storage's typed default. The remainder of the registry is untouched. -/
theorem registry_default (selected : select g btree pointers = some ids)
    {store : ObjectStore TaggedId} (roots : VfsRoots store)
    (head : roots.defaultVfs.map Subtype.val = g.roots.vfs.head?.map LocalId.tagged) :
    defaultVfs roots = some ids.registryHead :=
  Proofs.Machine.SQLite.Storage.ObjectRead.registry_default selected roots head

/-- In a represented graph, aliasing of the two VFS pointers identifies the
same object. Named open files can also use separately selected descriptors. -/
theorem vfs_eq_registryHead_iff (selected : select g btree pointers = some ids)
    (rep : g.Represents) : pointers.vfs = pointers.registryHead ↔ ids.vfs = ids.registryHead :=
  Proofs.Machine.SQLite.Storage.ObjectRead.vfs_eq_registryHead_iff selected rep

/-- The indexed Pager check and pointer selection agree on the file, cache
owner and selected VFS. OS identity and grants come from `resolveRead`. -/
theorem read_binding (selected : select g btree pointers = some ids)
    {handles : OpenFiles} {os : OsState} {grants : ReadGrants} {read : PagerRead}
    (binding : readForPager g.fields handles os grants ids.pager = some read) :
    read.cache = ids.cache ∧ read.binding.entry.vfs = ids.vfs ∧
      handles.resolveRead os grants ids.file = some read.binding :=
  Proofs.Machine.SQLite.Storage.ObjectRead.read_binding selected binding

/-- The cold exchange installs the OS slice in the selected slot. The second
acquisition returns those bytes from the resident, and the warm leaf call
returns the same row with no further VFS exchanges. -/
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
  Proofs.Machine.SQLite.Storage.ObjectRead.named_cold_warm selected binding capacity cache slot image number view key table
    pageSize snapshot found range vacant decoded

end Silmaril.Machine.SQLite.Storage.ObjectRead
