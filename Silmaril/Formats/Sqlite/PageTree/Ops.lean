module

public import Silmaril.Formats.Sqlite.File.Defs
public import Silmaril.Formats.Sqlite.PageTree.Thms
public import Silmaril.Prelude.Sector.Storage.Thms

/-!
# SQLite generic view adapters for page-tree backends

This module connects the draft `PageTree` store to the generic SQLite
`File.View.Ops` / `Page.Ops` / `Image.Ops` interfaces from
`Silmaril.Formats.Sqlite.File`.  The adapters are bounded views: `sub?` returns
another view over the same backing object and does not materialize arrays or
lists.

It also provides a bounded view for existing fixed 4096-byte `StoragePage`
representations (`ChunkPage`, `Page 12`, lane pages, ...), reusing their byte
lookup as the view observation.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree

/-- A bounded view into a `PageTree.Store`.  The view aliases the store; only
byte lookup reads from the backing `KBytes` tree. -/
structure StoreView where
  store : Store
  start : Nat
  length : Nat
  bounded : start + length ≤ store.logicalLen

namespace StoreView

/-- Full-store view, with no copy. -/
def ofStore (store : Store) : StoreView :=
  ⟨store, 0, store.logicalLen, by omega⟩

/-- Byte at a zero-based offset inside the view. -/
def byte? (view : StoreView) (offset : Nat) : Option UInt8 :=
  if offset < view.length then view.store.byte? (view.start + offset) else none

/-- Bounded subview over the same store. -/
def sub? (view : StoreView) (offset count : Nat) : Option StoreView :=
  if h : offset + count ≤ view.length then
    some ⟨view.store, view.start + offset, count, by have := view.bounded; omega⟩
  else none

instance instViewOps : Silmaril.Formats.Sqlite.File.View.Ops StoreView where
  extent := StoreView.length
  byte? := byte?
  sub? := sub?

instance instPageOps : Silmaril.Formats.Sqlite.File.Page.Ops StoreView StoreView where
  size := StoreView.length
  view := id

/-- A `PageTree.Image` as a 1-based page source whose pages are no-copy store views. -/
instance instImageOps : Silmaril.Formats.Sqlite.File.Image.Ops Image StoreView StoreView where
  pageSize := fun image => image.cfg.pageSize
  reservedBytes := fun image => image.cfg.reserved
  pageCount := fun image => image.logicalPageCount
  page? := fun image number =>
    if number = 0 ∨ image.logicalPageCount < number then none
    else (ofStore image.store).sub? (image.cfg.physicalOffset number 0) image.cfg.pageSize

end StoreView

/-- A bounded view into an existing fixed 4096-byte `StoragePage` value. -/
structure StoragePageView (P : Type) [StoragePage P] where
  page : P
  start : Nat
  length : Nat
  bounded : start + length ≤ 4096

namespace StoragePageView

variable {P : Type} [StoragePage P]

/-- Full-page view, with no copy. -/
def ofPage (page : P) : StoragePageView P :=
  ⟨page, 0, 4096, by omega⟩

/-- Byte at a zero-based offset inside the view. -/
def byte? (view : StoragePageView P) (offset : Nat) : Option UInt8 :=
  if h : offset < view.length then
    some (StoragePage.getByte view.page ⟨view.start + offset, by have := view.bounded; omega⟩)
  else none

/-- Bounded subview over the same fixed page. -/
def sub? (view : StoragePageView P) (offset count : Nat) : Option (StoragePageView P) :=
  if h : offset + count ≤ view.length then
    some ⟨view.page, view.start + offset, count, by have := view.bounded; omega⟩
  else none

instance instViewOps : Silmaril.Formats.Sqlite.File.View.Ops (StoragePageView P) where
  extent := StoragePageView.length
  byte? := byte?
  sub? := sub?

instance instPageOps : Silmaril.Formats.Sqlite.File.Page.Ops P (StoragePageView P) where
  size := fun _ => 4096
  view := ofPage

end StoragePageView

end Silmaril.Formats.Sqlite.PageTree
