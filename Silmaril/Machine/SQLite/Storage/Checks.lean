module

import Batteries.Data.Except
import Silmaril.Machine.SQLite.Storage.Thms
import Silmaril.Machine.SQLite.GlobalState.Thms
meta import Silmaril.Machine.SQLite.Storage.Defs
meta import Silmaril.Machine.SQLite.TrackB.Read.Defs

namespace Silmaril.Machine.SQLite.Storage

open GlobalState SqliteVfs
open Silmaril.Formats.Sqlite

private def vfs : LocalId .vfs := ⟨1⟩
private def fileId : LocalId .file := ⟨1⟩
private def pagerId : LocalId .pager := ⟨1⟩
private def owner : LocalId .pageCache := ⟨1⟩
private def otherOwner : LocalId .pageCache := ⟨2⟩
private def slot : BufferedPageSlot := ⟨0⟩
private def opened : VFS.Opened := ⟨"main.db", ⟨7⟩⟩
private def descriptor : DescriptorId := ⟨4⟩
private def aliasDescriptor : DescriptorId := ⟨5⟩
private def identity : FileId := ⟨12⟩

private def registeredVfs : LocalId .vfs := ⟨2⟩
private def registryKinds := (ObjectStore.empty : ObjectStore TaggedId).insert registeredVfs.tagged .vfs
private def registration : registryKinds.Ref .vfs :=
  ⟨registeredVfs.tagged, ObjectStore.lookup_insert_self _ _ _⟩
private def roots : VfsRoots registryKinds := ⟨[registration], by simp⟩

example : defaultVfs roots = some registeredVfs := rfl

private def os (bytes : Bytes) : OsState where
  paths path := if path = "main.db" ∨ path = "alias.db" then some identity else none
  descriptors fd := if fd = descriptor ∨ fd = aliasDescriptor then some identity else none
  files id := if id = identity then some bytes else none

private def handles : OpenFiles := fun id =>
  if id = fileId then some ⟨vfs, opened, .readOnly, descriptor⟩
  else if id = ⟨2⟩ then some ⟨vfs, { opened with path := "alias.db" }, .readWrite, aliasDescriptor⟩
  else none

private def grants : ReadGrants := ⟨fun _ _ => true, fun _ _ => some .shared⟩

private def store (mode : Mode) : IndexedStore :=
  (IndexedStore.empty.insert fileId ⟨some opened.path, some mode⟩).insert pagerId
    ⟨vfs, owner, fileId, ⟨10⟩, ⟨11⟩, none, 512⟩

-- Two opens share file bytes while retaining distinct modes and descriptors.
#guard
  (do
    let primary ← handles.resolveRead (os [9]) grants fileId
    let aliasRead ← handles.resolveRead (os [9]) grants ⟨2⟩
    return primary.identity == aliasRead.identity && primary.openFile != aliasRead.openFile &&
      defaultVfs roots != some primary.entry.vfs &&
      primary.entry.descriptor != aliasRead.entry.descriptor &&
      primary.file.mode opened.handle == some .readOnly &&
      aliasRead.file.mode opened.handle == some .readWrite &&
      (os [9]).descriptorBytes aliasRead.entry.descriptor == some primary.bytes
    : Option Bool).getD false

#guard
  let moved := { os [9] with paths := fun _ => some ⟨13⟩ }
  moved.descriptorBytes descriptor == some [9] && (handles.resolveRead moved grants fileId).isNone

#guard (handles.resolveRead (os [9]) { grants with io := fun _ _ => false } fileId).isNone
#guard (handles.resolveRead (os [9]) { grants with lock := fun _ _ => none } fileId).isNone
#guard (readForPager (store .readWrite) handles (os [9]) grants pagerId).isNone
#guard
  (do
    let read ← readForPager (store .readOnly) handles (os [9]) grants pagerId
    return read.cache == owner && read.main.opened == opened &&
      read.main.pageSize == 512 && read.binding.bytes == [9]
    : Option Bool).getD false

private def emptySlot : CacheState := fun cacheId whereAt =>
  if cacheId = owner ∧ whereAt = slot then some .vacant
  else if cacheId = otherOwner ∧ whereAt = slot then some .vacant
  else none

-- Matching numbers and generation tokens do not identify a resident across
-- different owners, open objects, backing files, or handle lifetimes.
#guard
  (do
    let read ← handles.resolveRead (os [9]) grants fileId
    let aliasRead ← handles.resolveRead (os [9]) grants ⟨2⟩
    let page := read.key 1 1
    let clean := emptySlot.installClean owner slot page [9]
    let dirty : CacheState := fun _ _ => some (.resident page [4] .dirty)
    let otherFile := emptySlot.installClean owner slot { page with identity := ⟨13⟩ } [9]
    let retired := emptySlot.installClean owner slot { page with page.handle := ⟨6⟩ } [9]
    return clean.readView owner read slot.index == some (.resident page.page [9]) &&
      clean.readView otherOwner read slot.index == some .vacant &&
      clean.readView owner aliasRead slot.index == none &&
      dirty owner slot == some (.resident page [4] .dirty) &&
      dirty.readView owner read slot.index == none &&
      otherFile.readView owner read slot.index == none &&
      retired.readView owner read slot.index == none
    : Option Bool).getD false

private def snapshot : WriteProfile.Snapshot := ⟨[⟨42, 7⟩], by decide⟩

private def checkLeaf (short : Bool) : Bool :=
  (do
    let image ← (WriteProfile.Image.encode snapshot).toOption
    let bytes := if short then image.toList.take 600 else image.toList
    let read ← readForPager (store .readOnly) handles (os bytes) grants pagerId
    let binding := read.binding
    let page := binding.key 2 read.main.pageSize
    let before := emptySlot.readView read.cache binding
    let cold := TrackB.Read.run (readOnly 1024) binding.file before slot.index page.page 42
    let warm := TrackB.Read.run (readOnly 1024) cold.file cold.cache slot.index page.page 42
    let expected : TrackA.Read.Result := if short then .error (.acquire .shortRead)
      else .ok (some (.integer 7))
    let after := if short then emptySlot
      else emptySlot.installClean read.cache slot page (readBytes bytes 512 512)
    return decide (cold.result = expected) && decide (warm.result = expected) &&
      cold.file == binding.file && warm.file == binding.file &&
      cold.exchanges.length == 1 && warm.exchanges.length == (if short then 1 else 0) &&
      cold.cache slot.index == after.readView read.cache binding slot.index &&
      after otherOwner slot == some .vacant
    : Option Bool).getD false

#guard checkLeaf false
#guard checkLeaf true

#print axioms defaultVfs_eq_some
#print axioms OpenFiles.resolveRead_spec
#print axioms ReadBinding.readAccess
#print axioms readForPager_spec
#print axioms CacheState.readView_installClean
#print axioms clean_hit
#print axioms named_cold_warm

end Silmaril.Machine.SQLite.Storage
