module

public import Silmaril.Machine.SQLite.GlobalState.ObjectGraph.Defs
public import Silmaril.Machine.SQLite.Storage.Defs

@[expose] public section

namespace Silmaril.Machine.SQLite.Storage.ObjectRead

open GlobalState ObjectGraph

/-- The selected internal pointers for a named main-file read. The registry
head and the Pager's VFS are independent observations. -/
structure ReadPointers (HeapId : Type) where
  btree : Pointer HeapId .btree
  pager : Pointer HeapId .pager
  file : Pointer HeapId .file
  cache : Pointer HeapId .pageCache
  vfs : Pointer HeapId .vfs
  registryHead : Pointer HeapId .vfs

structure ReadIds where
  pager : LocalId .pager
  file : LocalId .file
  cache : LocalId .pageCache
  vfs : LocalId .vfs
  registryHead : LocalId .vfs
  deriving DecidableEq

/-- Starting at the caller's selected Btree object, check its pointer and the
observed non-null fields and registry root against resident typed objects. -/
def select {HeapId Family Owner : Type} [BEq HeapId] [Hashable HeapId] [LawfulBEq HeapId]
    [DecidableEq HeapId] (g : Snapshot HeapId Family Owner) (btree : LocalId .btree)
    (pointers : ReadPointers HeapId) : Option ReadIds := do
  let tree ← g.node btree
  let some pager ← Field.btreePager.read tree.fields | none
  let node ← g.node pager
  let some file ← Field.pagerMainFile.read node.fields | none
  let some cache ← Field.pagerCache.read node.fields | none
  let some vfs ← Field.pagerVfs.read node.fields | none
  let head ← g.roots.vfs.head?
  if tree.pointer = pointers.btree ∧ node.pointer = pointers.pager ∧
      g.pointerTo file = some pointers.file ∧ g.pointerTo cache = some pointers.cache ∧
      g.pointerTo vfs = some pointers.vfs ∧ g.pointerTo head = some pointers.registryHead then
    some ⟨pager, file, cache, vfs, head⟩
  else none

end Silmaril.Machine.SQLite.Storage.ObjectRead
