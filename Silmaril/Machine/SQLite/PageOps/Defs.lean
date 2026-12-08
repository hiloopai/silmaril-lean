module

public import Silmaril.Machine.SqliteVfs.PageRead.Defs

/-! # Physical page operations (`Silmaril.Machine.SQLite.PageOps`)

A swappable monadic interface for reading and writing fixed-size database pages,
positioned between the byte-level VFS (`Silmaril.Machine.SqliteVfs`) and the
logical page store (`Silmaril.Semantics.Page`).

## Scope

PageOps operates at the **physical page boundary**: it addresses pages by 1-based
page number and a fixed page size (from the SQLite file header), and returns
typed errors for short reads, wrong page sizes, and ordinary I/O faults. It does
*not* interpret page content (B-tree nodes, overflow chains) — that is the
concern of the logical store layer above.

## Error discipline

`PageOps.Error` distinguishes:
- `shortRead`: the backing file is shorter than the requested page extent.
- `wrongPageSize`: the returned buffer length does not match the page size.
- `invalidPage`: the page number is out of the valid range (must be ≥ 1).
- `io`: an underlying I/O error from the VFS layer.

## `MonadPageOps` class

The `MonadPageOps` typeclass provides page-level read, write and page-count
capabilities in an arbitrary monad, mirroring how `Spec.Vfs.MonadVfs` (#9716)
provides byte-level VFS read/write/fileSize. `MonadPageOps` has:

- `pageRead : PageAddr → m (Except Error Bytes)` — read one page.
- `pageWrite : PageAddr → Bytes → m (Except Error Unit)` — write one page.
- `pageCount : Nat → m (Except Error Nat)` — query the page count.

Instances:
- **`Free`**: lifts each call to a one-step tree (specification / trace).
- **`StateM PageStore`**: pure state interpreter (testing).

## `MonadVfs` bridge (obligation, not in this module)

When `Spec.Vfs` (#9716) lands, the bridge is:

```
instance [Monad m] [MonadVfs N m] : MonadPageOps m where
  pageRead addr := do
    let reply ← vfsRead name path addr.offset addr.size
    pure (acceptPage addr.size reply)
  pageWrite addr content := do
    vfsWrite name path addr.offset content
  pageCount pageSize := do
    let r ← vfsFileSize name path
    pure (r.map (· / pageSize))
```

where `name : N`, `path : String` are supplied by the pager's open-file binding,
`acceptPage` checks length and maps short reads, and `vfsRead`/`vfsWrite`/
`vfsFileSize` are the `MonadVfs` convenience methods. This bridge does not
appear here because it depends on `Spec.Vfs.Defs` which is on a parallel branch.

## Coordination

- Does not import or modify `Session/{Defs,Thms}`, `Vfs/{Defs,Thms}`, CLI, or
  the sparse storage core.
- VFS bridge: `Spec.Vfs.MonadVfs` (#9716, task f53ad85a) provides `vfsRead`,
  `vfsWrite`, `vfsFileSize`; the bridge from `MonadVfs` to `MonadPageOps` is a
  separate follow-up once #9716 merges.
- Session-level integration is coordinated with session task 7fa92791.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.PageOps

open Silmaril.Machine.SqliteVfs

/-! ## Page addressing -/

/-- A page number and size for physical page I/O. Page numbers are 1-based
(SQLite convention). -/
structure PageAddr where
  /-- 1-based page number. -/
  number : Nat
  /-- Page size in bytes (from the file header). -/
  size : Nat
  deriving DecidableEq, Repr

/-- The byte offset of a page in the database file. -/
def PageAddr.offset (addr : PageAddr) : Nat := (addr.number - 1) * addr.size

/-- A page address is valid when the page number is positive and the size is
positive. This is the minimum admission criterion; the VFS layer imposes
additional range checks. -/
def PageAddr.Valid (addr : PageAddr) : Prop := 0 < addr.number ∧ 0 < addr.size

instance (addr : PageAddr) : Decidable addr.Valid := by
  unfold PageAddr.Valid; infer_instance

/-! ## Error type -/

/-- Typed errors for page-level I/O. These are distinct from the byte-level
VFS errors and from the logical page-store faults. -/
inductive Error where
  /-- The backing file is shorter than the requested page extent. -/
  | shortRead
  /-- The returned buffer length does not match the expected page size. -/
  | wrongPageSize
  /-- The page number is not in the valid range (must be ≥ 1). -/
  | invalidPage
  /-- An underlying I/O error propagated from the VFS layer. -/
  | io (reason : SqliteVfs.Error)
  deriving DecidableEq, Repr

/-! ## Page operations request type -/

/-- Page-level operations as a simple request type. -/
inductive Op where
  /-- Read the page at the given address. -/
  | read (addr : PageAddr)
  /-- Write the given bytes to the page at the given address. -/
  | write (addr : PageAddr) (content : Bytes)
  /-- Query the number of pages (file size ÷ page size). -/
  | pageCount (pageSize : Nat)

/-- The result type of each operation. -/
def Op.Result : Op → Type
  | .read _ => Except Error Bytes
  | .write .. => Except Error Unit
  | .pageCount _ => Except Error Nat

/-! ## Free monad -/

/-- A free monad over page operations. Suitable for equational reasoning
and trace analysis without committing to a concrete backing. -/
inductive Free (α : Type) where
  | ret (value : α)
  | step (op : Op) (next : Op.Result op → Free α)

namespace Free

def seq {α β : Type} (p : Free α) (f : α → Free β) : Free β :=
  match p with
  | .ret v => f v
  | .step op next => .step op (fun r => Free.seq (next r) f)

instance : Monad Free where
  pure := .ret
  bind := Free.seq

/-- Read a page. -/
def read (addr : PageAddr) : Free (Except Error Bytes) :=
  .step (.read addr) .ret

/-- Write a page. -/
def write (addr : PageAddr) (content : Bytes) : Free (Except Error Unit) :=
  .step (.write addr content) .ret

/-- Query the page count. -/
def pageCount (pageSize : Nat) : Free (Except Error Nat) :=
  .step (.pageCount pageSize) .ret

end Free

/-! ## `MonadPageOps` class

The page-level analog of `Spec.Vfs.MonadVfs` (#9716). Where `MonadVfs`
provides byte-level `perform : (op : Vfs.Op N) → m op.Resp`, this class
provides page-level operations with explicit error handling.

The class is intentionally *not* `perform`-based (unlike `MonadVfs`)
because page operations have uniform result types (`Except Error _`)
rather than request-dependent `Resp` types, so separate methods are
clearer. -/

/-- Data-plane page-level capability: read, write, and count pages in
an arbitrary effect `m`. Instantiate with `Free` for syntax or with
`StateM PageStore` for a pure-state interpreter.

The planned bridge from `Spec.Vfs.MonadVfs` (#9716) translates byte-level
VFS calls into page-granularity operations through this interface. -/
class MonadPageOps (m : Type → Type) where
  /-- Read one page, returning its content or a typed error. -/
  pageRead : PageAddr → m (Except Error Bytes)
  /-- Write one page, returning success or a typed error. -/
  pageWrite : PageAddr → Bytes → m (Except Error Unit)
  /-- Query the page count for a given page size. -/
  pageCount : Nat → m (Except Error Nat)

/-- In the free monad, `MonadPageOps` lifts each call to a one-step tree. -/
instance : MonadPageOps Free where
  pageRead addr := .step (.read addr) .ret
  pageWrite addr content := .step (.write addr content) .ret
  pageCount pageSize := .step (.pageCount pageSize) .ret

/-! ## Free interpreter: fold into any MonadPageOps -/

/-- Fold a `Free` program into any monad with `MonadPageOps`.

This is the universal handler: `Free` is a free monad over `Op`, and `fold`
interprets it in any monad carrying page capabilities. For example,
`prog.fold : StateM PageStore α` runs `prog` against a pure page store;
more generally, a future VFS-backed monad would work the same way.

**Relationship to `Free.runState`:** `runState` is a specialized interpreter
that pattern-matches on `PageStore` directly, avoiding class dispatch.
`fold` at `m = StateM PageStore` produces the same result through the
`MonadPageOps` class interface. Both exist because `runState` is simpler for
concrete computation, while `fold` demonstrates the universality. -/
def Free.fold {α : Type} {m : Type → Type} [Monad m] [MonadPageOps m] :
    Free α → m α
  | .ret v => pure v
  | .step (.read addr) next =>
    MonadPageOps.pageRead addr >>= fun r => (next r).fold
  | .step (.write addr content) next =>
    MonadPageOps.pageWrite addr content >>= fun r => (next r).fold
  | .step (.pageCount pageSize) next =>
    MonadPageOps.pageCount pageSize >>= fun r => (next r).fold

/-! ## Pure state interpreter -/

/-- A finite page store: a total function from page number to optional content.
Pages outside the domain are `none`. -/
structure PageStore where
  /-- The fixed page size in bytes for this store. -/
  pageSize : Nat
  /-- Number of allocated pages. -/
  count : Nat
  /-- Page content by 1-based page number. `none` for absent/uninitialized pages. -/
  pages : Nat → Option Bytes

namespace PageStore

/-- An empty store with no pages. -/
def empty (pageSize : Nat) : PageStore :=
  ⟨pageSize, 0, fun _ => none⟩

/-- A store with `n` pages, all initialized to `init`. -/
def uniform (pageSize : Nat) (n : Nat) (init : Bytes) : PageStore :=
  ⟨pageSize, n, fun k => if 1 ≤ k ∧ k ≤ n then some init else none⟩

/-- Read a page. Returns an error for invalid addresses, absent pages, or
wrong-sized content. -/
def readPage (store : PageStore) (addr : PageAddr) : Except Error Bytes :=
  if ¬ addr.Valid then .error .invalidPage
  else if addr.size ≠ store.pageSize then .error .wrongPageSize
  else match store.pages addr.number with
    | none => .error .shortRead
    | some bytes =>
      if bytes.length = addr.size then .ok bytes
      else .error .wrongPageSize

/-- Write a page. Returns an error for invalid addresses, wrong-sized content,
or page numbers beyond the current extent. -/
def writePage (store : PageStore) (addr : PageAddr) (content : Bytes) :
    Except Error PageStore :=
  if ¬ addr.Valid then .error .invalidPage
  else if addr.size ≠ store.pageSize then .error .wrongPageSize
  else if content.length ≠ addr.size then .error .wrongPageSize
  else if addr.number > store.count then .error .shortRead
  else .ok { store with
    pages := fun k => if k = addr.number then some content else store.pages k }

/-- Query the page count. -/
def queryPageCount (store : PageStore) (pageSize : Nat) : Except Error Nat :=
  if pageSize = 0 then .error .invalidPage
  else if pageSize ≠ store.pageSize then .error .wrongPageSize
  else .ok store.count

end PageStore

/-- The store-backed step function for page operations. -/
def pageStoreStep (store : PageStore) : (op : Op) → Op.Result op × PageStore
  | .read addr => (store.readPage addr, store)
  | .write addr content =>
    match store.writePage addr content with
    | .error e => (.error e, store)
    | .ok newStore => (.ok (), newStore)
  | .pageCount pageSize => (store.queryPageCount pageSize, store)

/-- The store handler wrapped for `StateM`, suitable for `MonadPageOps`. -/
def pageStoreHandler (op : Op) : StateM PageStore op.Result :=
  fun s => pageStoreStep s op

/-- Against a page store, `MonadPageOps` delegates to `pageStoreHandler`. -/
instance : MonadPageOps (StateM PageStore) where
  pageRead addr := fun s =>
    let (result, s') := pageStoreStep s (.read addr)
    (result, s')
  pageWrite addr content := fun s =>
    let (result, s') := pageStoreStep s (.write addr content)
    (result, s')
  pageCount pageSize := fun s =>
    let (result, s') := pageStoreStep s (.pageCount pageSize)
    (result, s')

/-! ## Free interpreter -/

/-- Run a `Free` program against a `PageStore`, threading state.

Each operation returns its own `Except Error _` as part of `α` — the
continuation decides how to handle per-op errors. `runState` itself always
succeeds; there is no outer error layer. (The previous version wrapped the
result in an `Except Error` that was always `.ok` — that was unfaithful.) -/
def Free.runState {α : Type} : Free α → PageStore → α × PageStore
  | .ret v, store => (v, store)
  | .step (.read addr) next, store =>
    let result := store.readPage addr
    Free.runState (next result) store
  | .step (.write addr content) next, store =>
    match store.writePage addr content with
    | .error e =>
      Free.runState (next (.error e)) store
    | .ok newStore =>
      Free.runState (next (.ok ())) newStore
  | .step (.pageCount pageSize) next, store =>
    let result := store.queryPageCount pageSize
    Free.runState (next result) store

/-! ## VFS adapter (read path) -/

/-- Lift a `SqliteVfs.PageRead.Page` to a `PageAddr`. -/
def PageAddr.ofPageRead (page : PageRead.Page) : PageAddr :=
  ⟨page.number, page.size⟩

/-- Lift the VFS `PageRead.FillError` to a `PageOps.Error`. -/
def Error.ofFillError : PageRead.FillError → Error
  | .unavailableSlot => .invalidPage
  | .invalidPage => .invalidPage
  | .shortRead => .shortRead
  | .wrongLength => .wrongPageSize
  | .vfs reason => .io reason

/-- Accept a `ReadReply` as a page-sized result, mapping short reads and
wrong lengths to `PageOps.Error`. This is the page-level acceptance
function that sits between `Spec.Vfs.vfsRead` (which returns `ReadReply`)
and `MonadPageOps.pageRead` (which returns `Except Error Bytes`).

When the `MonadVfs` bridge lands, the `pageRead` instance uses:
```
let reply ← vfsRead name path addr.offset addr.size
pure (acceptReply addr.size reply)
``` -/
def acceptReply (expectedSize : Nat) : ReadReply → Except Error Bytes
  | .ok bytes => if bytes.length = expectedSize then .ok bytes else .error .wrongPageSize
  | .shortRead _ => .error .shortRead
  | .error reason => .error (.io reason)

/-! ## Effect-polymorphic page programs -/

/-- Write then read in any monad with page capabilities. -/
def writeReadPoly {m : Type → Type} [Monad m] [MonadPageOps m]
    (addr : PageAddr) (content : Bytes) : m (Except Error Bytes) := do
  let r ← MonadPageOps.pageWrite addr content
  match r with
  | .ok () => MonadPageOps.pageRead addr
  | .error e => pure (.error e)

/-! ## Checked examples (definitions only; proofs in Thms)

**Model disclaimer:** Test pages use size 4 for concreteness. These are model
examples exercising the interface contract (addressing, error propagation,
roundtrip, neighbor isolation), not validated SQLite file headers. Real SQLite
databases use page sizes from 512 to 65536 bytes, specified in the database
file header at offset 16. -/

/-- A store with two 4-byte pages for the roundtrip example.

Size 4 is a model choice for concise checked examples; SQLite page sizes
are 512–65536. -/
def exampleStore : PageStore :=
  PageStore.uniform 4 2 [0, 0, 0, 0]

/-- The address of page 1 at size 4. -/
def exampleAddr : PageAddr := ⟨1, 4⟩

/-- The address of page 2 (neighbor of page 1) at size 4. -/
def neighborAddr : PageAddr := ⟨2, 4⟩

/-- An address beyond the store extent (page 5 in a 2-page store). -/
def beyondAddr : PageAddr := ⟨5, 4⟩

/-- The content to write in the roundtrip example. -/
def exampleContent : Bytes := [0x41, 0x42, 0x43, 0x44]

/-- Write then read: the program used in the roundtrip example. -/
def writeReadProgram (addr : PageAddr) (content : Bytes) :
    Free (Except Error Bytes) :=
  .step (.write addr content) fun
    | .error e => .ret (.error e)
    | .ok () => .step (.read addr) .ret

end Silmaril.Machine.SQLite.PageOps
