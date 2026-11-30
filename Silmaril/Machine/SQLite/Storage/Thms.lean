module

public import Silmaril.Machine.SQLite.Storage.Defs
public import Silmaril.Machine.SQLite.TrackA.Read.Adapter.Thms
public import Silmaril.Machine.SQLite.TrackB.Read.Interaction.Thms
import Silmaril.Proofs.Machine.SQLite.Storage.Read

public section

namespace Silmaril.Machine.SQLite.Storage

open GlobalState SqliteVfs
open Silmaril.Formats.Sqlite
open Silmaril.Semantics
open TrackA.Read.Adapter (Acquire Observes Returns handlePager pagerTwice stagedCall)
open TrackA.Read.Interaction (vfsTree)
open FileView.Admission.VdbeLeaf (btreeHeaderOffset)

theorem defaultVfs_eq_some {store : ObjectStore TaggedId} (roots : VfsRoots store)
    (id : LocalId .vfs) :
    defaultVfs roots = some id ↔ roots.defaultVfs.map Subtype.val = some id.tagged :=
  Proofs.Machine.SQLite.Storage.defaultVfs_eq_some roots id

theorem OpenFiles.resolveRead_spec {handles : OpenFiles} {os : OsState} {grants : ReadGrants}
    {id : LocalId .file} {read : ReadBinding}
    (resolved : handles.resolveRead os grants id = some read) :
    read.openFile = id ∧ handles id = some read.entry ∧
      os.paths read.entry.opened.path = some read.identity ∧
      os.descriptors read.entry.descriptor = some read.identity ∧
      os.files read.identity = some read.bytes ∧
      grants.io read.entry.descriptor read.identity = true ∧
      grants.lock read.entry.descriptor read.identity = some read.lock :=
  Proofs.Machine.SQLite.Storage.resolveRead_spec resolved

theorem ReadBinding.live (read : ReadBinding) :
    read.entry.opened.Live read.namedFiles read.file read.entry.mode := by
  simp [VFS.Opened.Live, namedFiles, file, FileState.mode]

theorem ReadBinding.readAccess (read : ReadBinding) (number size : Nat) :
    Pager.ReadAccess read.namedFiles read.entry.opened read.pagerGrant read.file
      (read.key number size).page :=
  ⟨⟨rfl, Or.inl rfl⟩, ⟨read.entry.mode, read.live⟩, rfl⟩

/-- The checked Pager input agrees with the landed main-file adapter and
carries its read-access premise for each page number. -/
theorem readForPager_spec {store : IndexedStore} {handles : OpenFiles} {os : OsState}
    {grants : ReadGrants} {id : LocalId .pager} {read : PagerRead}
    (resolved : readForPager store handles os grants id = some read) :
    ∃ pager : PagerFields LocalId,
      store.lookup id = some pager ∧ pager.cache = read.cache ∧ pager.vfs = read.binding.entry.vfs ∧
      handles.resolveRead os grants pager.mainFile = some read.binding ∧
      store.namedMainFile id read.binding.entry.opened.handle = some read.main ∧
      read.main.opened = read.binding.entry.opened ∧ read.main.mode = read.binding.entry.mode ∧
      read.main.pageSize = pager.pageSize ∧
      ∀ number, Pager.ReadAccess read.binding.namedFiles read.main.opened read.binding.pagerGrant
        read.binding.file (read.main.page number) :=
  Proofs.Machine.SQLite.Storage.readForPager_spec resolved

@[simp] theorem CacheState.installClean_self (cache : CacheState) (owner : LocalId .pageCache)
    (slot : BufferedPageSlot) (key : PageKey) (bytes : Bytes) :
    cache.installClean owner slot key bytes owner slot = some (.resident key bytes .clean) := by
  simp [installClean]

theorem CacheState.installClean_other (cache : CacheState) (owner otherOwner : LocalId .pageCache)
    (slot otherSlot : BufferedPageSlot) (key : PageKey) (bytes : Bytes)
    (different : otherOwner ≠ owner ∨ otherSlot ≠ slot) :
    cache.installClean owner slot key bytes otherOwner otherSlot = cache otherOwner otherSlot := by
  rcases different with h | h <;> simp [installClean, h]

theorem CacheState.readView_installClean (cache : CacheState) (owner : LocalId .pageCache)
    (slot : BufferedPageSlot) (read : ReadBinding) (number size : Nat) (bytes : Bytes) :
    (cache.installClean owner slot (read.key number size) bytes).readView owner read =
      (cache.readView owner read).install slot.index (read.key number size).page bytes :=
  Proofs.Machine.SQLite.Storage.readView_installClean cache owner slot read number size bytes

/-- A clean resident can supply the current backing slice without an I/O
exchange when the caller establishes its agreement with that snapshot. -/
theorem clean_hit {handles : OpenFiles} {os : OsState} {grants : ReadGrants}
    {id : LocalId .file} {read : ReadBinding}
    (resolved : handles.resolveRead os grants id = some read)
    (capacity : Nat) (cache : CacheState) (owner : LocalId .pageCache)
    (slot : BufferedPageSlot) (number size : Nat) {bytes : Bytes}
    (resident : cache owner slot = some (.resident (read.key number size) bytes .clean))
    (agrees : CleanAgreement os (read.key number size) bytes) :
    let page := (read.key number size).page
    let view := cache.readView owner read
    PageRead.Acquire.acquire (readOnly capacity) read.file view slot.index page =
      ⟨.ok (readBytes read.bytes page.offset page.size), read.file, view, []⟩ :=
  Proofs.Machine.SQLite.Storage.clean_hit resolved capacity cache owner slot number size resident
    agrees

/-- For a resolved named file and an admitted leaf, the actual B-tree runs,
typed Pager returns and VFS observations use the selected owner's slot.
The one complete exchange establishes backing agreement for the installation. -/
theorem named_cold_warm {handles : OpenFiles} {os : OsState} {grants : ReadGrants}
    {id : LocalId .file} {read : ReadBinding}
    (resolved : handles.resolveRead os grants id = some read)
    (capacity : Nat) (cache : CacheState) (owner : LocalId .pageCache) (slot : BufferedPageSlot)
    (image : File.Image) (number : Nat) (view : File.View) (key : Int64) (table : Vdbe.Table)
    (snapshot : read.bytes = image.source.toList) (found : image.page? number = some view)
    (range : ReadRange ((number - 1) * image.header.pageSize : Nat) image.header.pageSize)
    (owned : cache owner slot = some .vacant)
    (decoded : FileView.VdbeLeaf.table? view (btreeHeaderOffset number) = some table) :
    let address := read.key number image.header.pageSize
    let page := address.page
    let before := cache.readView owner read
    let request : Acquire := ⟨slot.index, page⟩
    let backing := readOnly capacity
    let memory := TrackB.Read.leafMemory number table
    ∃ bytes row,
      let after := (cache.installClean owner slot address bytes).readView owner read
      let trace : Trace := [⟨page.request, .ok bytes⟩]
      let cold : TrackA.Read.Outcome FileState := ⟨.ok (TrackB.Read.project row), read.file, after, trace⟩
      let warm : TrackA.Read.Outcome FileState := ⟨cold.result, read.file, after, []⟩
      CleanAgreement os address bytes ∧
      FileView.VdbeLeaf.table? (TrackB.Read.acquiredView bytes) (btreeHeaderOffset number) = some table ∧
      Page.Run TrackB.Read.leafModel (TrackB.Read.pageLookup number key) memory []
        (.returned row memory) ∧
      TrackB.Read.run backing read.file before slot.index page key = cold ∧
      TrackB.Read.run backing cold.file cold.cache slot.index page key = warm ∧
      Returns (pagerTwice (stagedCall request key)) (handlePager backing)
        (read.file, before, []) (read.file, after, trace)
        ((cold.result, after), (warm.result, after)) ∧
      Observes (vfsTree before slot.index page key) cold ∧
      Observes (vfsTree after slot.index page key) warm ∧
      Trace.Valid backing read.file trace read.file :=
  Proofs.Machine.SQLite.Storage.named_cold_warm resolved capacity cache owner slot image number
    view key table snapshot found range owned decoded

end Silmaril.Machine.SQLite.Storage
