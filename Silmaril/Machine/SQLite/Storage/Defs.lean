module

public import Silmaril.Machine.SQLite.GlobalState.Roots
public import Silmaril.Machine.SQLite.GlobalState.StructObservations

@[expose] public section

namespace Silmaril.Machine.SQLite.Storage

open GlobalState
open SqliteVfs

/-- The ordered registry already lives in `VfsRoots`. Read its default in the
same typed identity space as the open-file entries. -/
def defaultVfs {store : ObjectStore TaggedId} (roots : VfsRoots store) :
    Option (LocalId .vfs) :=
  roots.defaultVfs.bind fun ref =>
    match ref.val with
    | ⟨.vfs, slot⟩ => some ⟨slot⟩
    | _ => none

/-- Abstract OS file identity. Different directory entries and descriptors
can refer to the same file. -/
structure FileId where
  token : Nat
  deriving DecidableEq, Repr

/-- An abstract descriptor lifetime. A recycled native descriptor number
would need a new token. -/
structure DescriptorId where
  token : Nat
  deriving DecidableEq, Repr

structure OsState where
  paths : String → Option FileId
  descriptors : DescriptorId → Option FileId
  files : FileId → Option Bytes

def OsState.descriptorBytes (os : OsState) (descriptor : DescriptorId) : Option Bytes :=
  (os.descriptors descriptor).bind os.files

/-- Environment assumptions for the selected serial read. Grants are scoped
to a descriptor lifetime and the file it currently addresses. -/
structure ReadGrants where
  io : DescriptorId → FileId → Bool
  lock : DescriptorId → FileId → Option Pager.LockLevel

/-- The live handle resides in a typed SQLite file object. Its VFS identity
survives independently of registry membership. The Track A generation is
local to the selected backing. -/
structure OpenFile where
  vfs : LocalId .vfs
  opened : VFS.Opened
  mode : Mode
  descriptor : DescriptorId
  deriving DecidableEq, Repr

abbrev OpenFiles := LocalId .file → Option OpenFile

structure ReadBinding where
  openFile : LocalId .file
  entry : OpenFile
  identity : FileId
  bytes : Bytes
  lock : Pager.LockLevel

/-- Resolve a named read only when the stored open path and descriptor
agree on the file and both environment grants are supplied. -/
def OpenFiles.resolveRead (handles : OpenFiles) (os : OsState) (grants : ReadGrants)
    (id : LocalId .file) : Option ReadBinding := do
  let entry ← handles id
  let identity ← os.descriptors entry.descriptor
  if os.paths entry.opened.path = some identity then
    let bytes ← os.files identity
    if grants.io entry.descriptor identity then
      let lock ← grants.lock entry.descriptor identity
      return ⟨id, entry, identity, bytes, lock⟩
    else none
  else none

def ReadBinding.file (read : ReadBinding) : FileState :=
  ⟨read.bytes, some read.entry.mode, read.entry.opened.handle.generation⟩

/-- A selected-file projection of the OS snapshot into the existing
one-backing named read profile. -/
def ReadBinding.namedFiles (read : ReadBinding) : VFS.FileMap :=
  fun path => if path = read.entry.opened.path then some read.file else none

def ReadBinding.pagerGrant (read : ReadBinding) : Pager.LockGrant :=
  ⟨read.entry.opened, read.lock⟩

structure PagerRead where
  cache : LocalId .pageCache
  main : NamedMainFile
  binding : ReadBinding

/-- Connect the landed Pager payload to its selected main file and cache
owner. Check the VFS, path, and mode against the open-file entry. -/
def readForPager (store : IndexedStore) (handles : OpenFiles) (os : OsState)
    (grants : ReadGrants) (id : LocalId .pager) : Option PagerRead := do
  let pager ← store.lookup id
  let read ← handles.resolveRead os grants pager.mainFile
  let main ← store.namedMainFile id read.entry.opened.handle
  if pager.vfs = read.entry.vfs ∧ main.opened = read.entry.opened ∧ main.mode = read.entry.mode then
    return ⟨pager.cache, main, read⟩
  else none

/-- An owned slot records the file object, backing identity, and the
backing-local page address, including its handle generation. -/
structure PageKey where
  openFile : LocalId .file
  identity : FileId
  page : PageRead.Page
  deriving DecidableEq, Repr

def ReadBinding.key (read : ReadBinding) (number size : Nat) : PageKey :=
  ⟨read.openFile, read.identity, ⟨read.entry.opened.handle, number, size⟩⟩

inductive PageStatus where
  | clean
  | dirty
  deriving DecidableEq, Repr

inductive CacheSlot where
  | vacant
  | resident (key : PageKey) (bytes : Bytes) (status : PageStatus)
  deriving DecidableEq, Repr

abbrev CacheState := LocalId .pageCache → BufferedPageSlot → Option CacheSlot

/-- Agreement describes a complete backing slice. The resident's status and
its agreement with backing are independent observations. -/
def CleanAgreement (os : OsState) (key : PageKey) (bytes : Bytes) : Prop :=
  key.page.Admitted ∧ ∃ backing, os.files key.identity = some backing ∧
    key.page.offset + key.page.size ≤ backing.length ∧
    bytes = readBytes backing key.page.offset key.page.size

/-- Observe one owner's slots through a selected open lifetime. Unsupported
residents are outside this read view and remain occupied in the source. -/
def CacheState.readView (cache : CacheState) (owner : LocalId .pageCache)
    (read : ReadBinding) : PageRead.Cache := fun slot =>
  match cache owner ⟨slot⟩ with
  | some .vacant => some .vacant
  | some (.resident key bytes .clean) =>
    if key.openFile = read.openFile ∧ key.identity = read.identity ∧
        key.page.handle = read.entry.opened.handle then
      some (.resident key.page bytes)
    else none
  | _ => none

/-- Represent the installation observed after an admitted cold fill. -/
def CacheState.installClean (cache : CacheState) (owner : LocalId .pageCache)
    (slot : BufferedPageSlot) (key : PageKey) (bytes : Bytes) : CacheState :=
  fun otherOwner otherSlot =>
    if otherOwner = owner ∧ otherSlot = slot then some (.resident key bytes .clean)
    else cache otherOwner otherSlot

end Silmaril.Machine.SQLite.Storage
