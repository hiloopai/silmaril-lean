module

public import Silmaril.Machine.SQLite.Storage.Defs
public import Silmaril.Machine.SQLite.TrackA.Read.Adapter.Thms
public import Silmaril.Machine.SQLite.TrackB.Read.Interaction.Thms
import Silmaril.Formats.Sqlite.File.Thms
import Silmaril.Machine.SqliteVfs.PageRead.Acquire.Thms

public section

namespace Silmaril.Proofs.Machine.SQLite.Storage

open Silmaril.Machine.SQLite
open Silmaril.Machine.SQLite.Storage
open Silmaril.Machine.SQLite.GlobalState
open Silmaril.Machine.SqliteVfs
open Silmaril.Formats.Sqlite
open Silmaril.Semantics
open TrackA.Read.Adapter (Acquire Observes Returns handlePager pagerTwice stagedCall)
open TrackA.Read.Interaction (vfsTree)
open FileView.Admission.VdbeLeaf (btreeHeaderOffset)

theorem defaultVfs_eq_some {store : ObjectStore TaggedId} (roots : VfsRoots store)
    (id : LocalId .vfs) :
    defaultVfs roots = some id ↔ roots.defaultVfs.map Subtype.val = some id.tagged := by
  cases head : roots.defaultVfs with
  | none => simp [defaultVfs, head]
  | some ref =>
    obtain ⟨⟨kind, slot⟩, _⟩ := ref
    cases kind <;> cases id <;> simp [defaultVfs, head, LocalId.tagged]

theorem resolveRead_spec {handles : OpenFiles} {os : OsState} {grants : ReadGrants}
    {id : LocalId .file} {read : ReadBinding}
    (resolved : handles.resolveRead os grants id = some read) :
    read.openFile = id ∧ handles id = some read.entry ∧
      os.paths read.entry.opened.path = some read.identity ∧
      os.descriptors read.entry.descriptor = some read.identity ∧
      os.files read.identity = some read.bytes ∧
      grants.io read.entry.descriptor read.identity = true ∧
      grants.lock read.entry.descriptor read.identity = some read.lock := by
  cases entryFound : handles id with
  | none => simp [OpenFiles.resolveRead, entryFound] at resolved
  | some entry =>
    cases descriptorFound : os.descriptors entry.descriptor with
    | none => simp [OpenFiles.resolveRead, entryFound, descriptorFound] at resolved
    | some identity =>
      by_cases pathFound : os.paths entry.opened.path = some identity
      · cases bytesFound : os.files identity with
        | none => simp [OpenFiles.resolveRead, entryFound, descriptorFound, pathFound, bytesFound] at resolved
        | some bytes =>
          by_cases ioGranted : grants.io entry.descriptor identity = true
          · cases lockGranted : grants.lock entry.descriptor identity with
            | none =>
              simp [OpenFiles.resolveRead, entryFound, descriptorFound, pathFound, bytesFound,
                ioGranted, lockGranted] at resolved
            | some lock =>
              simp [OpenFiles.resolveRead, entryFound, descriptorFound, pathFound, bytesFound,
                ioGranted, lockGranted] at resolved
              subst read
              exact ⟨rfl, rfl, pathFound, descriptorFound, bytesFound, ioGranted, lockGranted⟩
          · simp [OpenFiles.resolveRead, entryFound, descriptorFound, pathFound, bytesFound,
              ioGranted] at resolved
      · simp [OpenFiles.resolveRead, entryFound, descriptorFound, pathFound] at resolved

private theorem named_pageSize {store : IndexedStore} {id : LocalId .pager}
    {pager : PagerFields LocalId} {handle : Handle} {main : NamedMainFile}
    (pagerFound : store.lookup id = some pager)
    (mainFound : store.namedMainFile id handle = some main) : main.pageSize = pager.pageSize := by
  simp only [IndexedStore.namedMainFile, Option.bind_eq_bind, pagerFound] at mainFound
  change (store.lookup pager.mainFile).bind (fun file => do
    let path ← file.path
    let mode ← file.openMode
    return ⟨⟨path, handle⟩, mode, pager.pageSize⟩) = some main at mainFound
  cases fileFound : store.lookup pager.mainFile with
  | none => simp [fileFound] at mainFound
  | some file =>
    cases path : file.path <;> cases mode : file.openMode <;>
      simp [fileFound, path, mode] at mainFound
    subst main
    rfl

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
        read.binding.file (read.main.page number) := by
  cases pagerFound : store.lookup id with
  | none => simp [readForPager, pagerFound] at resolved
  | some pager =>
    cases bindingFound : handles.resolveRead os grants pager.mainFile with
    | none => simp [readForPager, pagerFound, bindingFound] at resolved
    | some readBinding =>
      cases mainFound : store.namedMainFile id readBinding.entry.opened.handle with
      | none => simp [readForPager, pagerFound, bindingFound, mainFound] at resolved
      | some main =>
        by_cases compatible : pager.vfs = readBinding.entry.vfs ∧
            main.opened = readBinding.entry.opened ∧ main.mode = readBinding.entry.mode
        · simp [readForPager, pagerFound, bindingFound, mainFound, compatible] at resolved
          subst read
          obtain ⟨vfs, opened, mode⟩ := compatible
          refine ⟨pager, rfl, rfl, vfs, bindingFound, mainFound, opened, mode,
            named_pageSize pagerFound mainFound, fun number => ?_⟩
          apply main.readAccess number
          · simp [opened, mode, VFS.Opened.Live, ReadBinding.namedFiles, ReadBinding.file, FileState.mode]
          · exact ⟨opened.symm, Or.inl rfl⟩
        · simp [readForPager, pagerFound, bindingFound, mainFound, compatible] at resolved

theorem readView_installClean (cache : CacheState) (owner : LocalId .pageCache)
    (slot : BufferedPageSlot) (read : ReadBinding) (number size : Nat) (bytes : Bytes) :
    (cache.installClean owner slot (read.key number size) bytes).readView owner read =
      (cache.readView owner read).install slot.index (read.key number size).page bytes := by
  cases slot with | mk index =>
  funext other
  by_cases atSlot : other = index
  · simp [CacheState.readView, CacheState.installClean, PageRead.Cache.install, atSlot, ReadBinding.key]
  · simp [CacheState.readView, CacheState.installClean, PageRead.Cache.install, atSlot]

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
      ⟨.ok (readBytes read.bytes page.offset page.size), read.file, view, []⟩ := by
  obtain ⟨_, backing, found, _, exactBytes⟩ := agrees
  obtain ⟨_, _, _, _, bytesFound, _, _⟩ := resolveRead_spec resolved
  have same := Option.some.inj (found.symm.trans bytesFound)
  cases same
  have hit : PageRead.CacheHit.lookup (cache.readView owner read) slot.index (read.key number size).page =
      some bytes := by
    cases slot
    simp [PageRead.CacheHit.lookup, CacheState.readView, resident, ReadBinding.key]
  dsimp only
  rw [PageRead.Acquire.acquire_hit _ _ _ _ _ hit, ← exactBytes]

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
      Trace.Valid backing read.file trace read.file := by
  let page : PageRead.Page := ⟨read.entry.opened.handle, number, image.header.pageSize⟩
  let before := cache.readView owner read
  have live : (read.file.mode read.entry.opened.handle).isNone = false := by
    simp [ReadBinding.file, FileState.mode]
  have vacant : before slot.index = some .vacant := by
    cases slot
    simp [before, CacheState.readView, owned]
  obtain ⟨bytes, row, copied, run, cold, warm, trace⟩ := TrackB.Read.readOnly_cold_warm_page
    capacity read.file image number view read.entry.opened.handle before slot.index
      key table snapshot found live range vacant decoded
  rw [warm, cold] at trace
  simp only [List.append_nil] at trace
  have reply : (readOnly capacity read.file page.request).1 = .ok bytes := by
    cases trace with
    | cons step _ => exact congrArg Prod.fst step
  obtain ⟨positive, _, source, start, length⟩ := image.page?_spec number view found
  have complete : page.offset + page.size ≤ read.file.bytes.length := by
    change (number - 1) * image.header.pageSize + image.header.pageSize ≤ read.bytes.length
    simpa [source, start, length, snapshot] using view.bounded
  have addressRange : ReadRange page.offset page.size := range
  have mode : read.file.mode page.handle = some read.entry.mode := by
    simp [page, ReadBinding.file, FileState.mode]
  have backedReply : (readOnly capacity read.file page.request).1 =
      .ok (readBytes read.file.bytes page.offset page.size) := by
    simp [PageRead.Page.request, backing, mode, addressRange, readBacking, complete]
    rfl
  have exactBytes : bytes = readBytes read.bytes page.offset page.size :=
    ReadReply.ok.inj (reply.symm.trans backedReply)
  have first : TrackB.Read.run (readOnly capacity) read.file before slot.index page key =
      ⟨.ok (TrackB.Read.project row), read.file, before.install slot.index page bytes,
        [⟨page.request, .ok bytes⟩]⟩ := cold
  have second : TrackB.Read.run (readOnly capacity) read.file (before.install slot.index page bytes)
      slot.index page key =
      ⟨.ok (TrackB.Read.project row), read.file, before.install slot.index page bytes, []⟩ := by
    simpa only [cold] using warm
  have stagedCold := (TrackB.Read.run_eq_staged (readOnly capacity)
    read.file before slot.index page key).symm.trans first
  have stagedWarm := (TrackB.Read.run_eq_staged (readOnly capacity)
    read.file (before.install slot.index page bytes) slot.index page key).symm.trans second
  have twice := (TrackA.Read.Adapter.pagerTwice_agrees (readOnly capacity)
    read.file before [] ⟨slot.index, page⟩ key).1
  have coldVfs := (TrackB.Read.Interaction.vfsTree_observes_run (readOnly capacity)
    read.file before slot.index page key).2
  have warmVfs := (TrackB.Read.Interaction.vfsTree_observes_run (readOnly capacity)
    read.file (before.install slot.index page bytes) slot.index page key).2
  dsimp only at twice coldVfs warmVfs
  simp only [stagedCold, stagedWarm, List.nil_append, List.append_nil] at twice
  rw [first] at coldVfs
  rw [second] at warmVfs
  dsimp only
  refine ⟨bytes, row, ?_, copied, run, ?_⟩
  · obtain ⟨_, _, _, _, bytesFound, _, _⟩ := resolveRead_spec resolved
    exact ⟨⟨positive, addressRange⟩, read.bytes, bytesFound, complete, exactBytes⟩
  rw [readView_installClean]
  exact ⟨first, second, twice, coldVfs, warmVfs, trace⟩

end Silmaril.Proofs.Machine.SQLite.Storage
