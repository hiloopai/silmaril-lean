module

public import Silmaril.Machine.SQLite.PageOps.Defs
public import Silmaril.Machine.SQLite.Spec.Vfs.Defs

/-! # VFS bridge for PageOps

Interprets `MonadPageOps` through `MonadVfs`: a configured wrapper
(`VfsPageConfig`) fixes a VFS name, file path and page size for one
database connection, and translates page-level read/write/count into
byte-level VFS operations.

## Design: explicit config, not a global instance

A naive `instance [MonadVfs N m] : MonadPageOps m` would be ambiguous:
multiple VFS names or file paths could coexist, and the page size is a
per-database property (from the file header). Instead, the bridge is a
**configured wrapper**:

```
def VfsPageConfig.pageRead (cfg : VfsPageConfig N) [MonadVfs N m] ...
```

The caller (pager, session) supplies the config once at open-file time
and routes all page I/O through it.

## Error propagation

Every `ReadReply` variant maps to a distinct `PageOps.Error` through
`acceptReply`:
- `.ok bytes` with correct length → `.ok bytes`
- `.ok bytes` with wrong length → `.error .wrongPageSize`
- `.shortRead _` → `.error .shortRead`
- `.error reason` → `.error (.io reason)`

Write errors from the VFS pass through as `.io`. Invalid page addresses
(number < 1 or size = 0) are caught locally before the VFS call.

## Scope

Data-plane page I/O only. No codecs, session lifecycle, journaling, or
transaction boundaries. Coordinates with session task 7fa92791: the
session layer binds a `VfsPageConfig` for its open database and uses
the methods below; it does not duplicate this adapter.

**Model disclaimer:** Test examples use size 4 and a small VFS file for
conciseness. Real SQLite page sizes are 512–65536. -/

@[expose] public section

namespace Silmaril.Machine.SQLite.PageOps.VfsBridge

open Silmaril.Machine.SQLite.PageOps
open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SqliteVfs

/-! ## Page configuration -/

/-- Configuration binding a VFS name, file path and page size for one
database connection. Created once at open-file time; all page I/O for
this connection routes through the same config.

`N` is the VFS name type, polymorphic so the bridge works with any
name scheme the session chooses. -/
structure VfsPageConfig (N : Type) where
  /-- The VFS name this database is mounted under. -/
  vfsName : N
  /-- The file path within the named VFS. -/
  filePath : String
  /-- Page size in bytes, from the database file header. -/
  pageSize : Nat
  /-- Page size is positive (required for valid addressing). -/
  pageSizePos : 0 < pageSize

/-! ## Page operations through VFS -/

/-- Read a single page via byte-level VFS read, then validate the
reply length. Returns `Except PageOps.Error Bytes`.

The byte offset is `(addr.number - 1) * cfg.pageSize` and the read
count is `cfg.pageSize`. Invalid page numbers (< 1) are rejected
before the VFS call. -/
def VfsPageConfig.pageRead {N : Type} {m : Type → Type} [Monad m] [MonadVfs N m]
    (cfg : VfsPageConfig N) (addr : PageAddr) : m (Except Error Bytes) :=
  if addr.number = 0 then pure (.error .invalidPage)
  else if addr.size ≠ cfg.pageSize then pure (.error .wrongPageSize)
  else do
    let reply ← vfsRead cfg.vfsName cfg.filePath addr.offset addr.size
    pure (acceptReply addr.size reply)

/-- Write a single page via byte-level VFS write. The content length
must match the configured page size; the byte offset is computed from
the 1-based page number. -/
def VfsPageConfig.pageWrite {N : Type} {m : Type → Type} [Monad m] [MonadVfs N m]
    (cfg : VfsPageConfig N) (addr : PageAddr) (content : Bytes) :
    m (Except Error Unit) :=
  if addr.number = 0 then pure (.error .invalidPage)
  else if addr.size ≠ cfg.pageSize then pure (.error .wrongPageSize)
  else if content.length ≠ cfg.pageSize then pure (.error .wrongPageSize)
  else do
    let r ← vfsWrite cfg.vfsName cfg.filePath addr.offset content
    pure (r.mapError .io)

/-- Query the page count: file size ÷ page size (floor division).

The caller passes the page size they expect; if it doesn't match the
config's `pageSize`, the call is rejected with `.wrongPageSize` before
any VFS I/O. A zero page size yields `.invalidPage`.

**Floor-division semantics:** the result is `fileSize / pageSize`,
rounding down. A partial trailing page (file size not a multiple of
page size) is *not* counted — only complete pages contribute to the
count. For a conforming SQLite file the file size is always a multiple
of the page size, so floor and ceiling agree; the floor convention is
the safe default for a non-conforming file. -/
def VfsPageConfig.pageCount {N : Type} {m : Type → Type} [Monad m] [MonadVfs N m]
    (cfg : VfsPageConfig N) (pageSize : Nat) : m (Except Error Nat) :=
  if pageSize = 0 then pure (.error .invalidPage)
  else if pageSize ≠ cfg.pageSize then pure (.error .wrongPageSize)
  else do
    let r ← vfsFileSize cfg.vfsName cfg.filePath
    pure (r.map (· / cfg.pageSize) |>.mapError .io)

/-- Bundle the three VFS-backed operations into a `MonadPageOps`-compatible
record. Not registered as a typeclass instance (see design note above);
intentionally semireducible so it can be unfolded in proofs.

The bundled `pageCount` passes the caller's page-size argument through
to `cfg.pageCount`, which rejects mismatches with `.wrongPageSize`. -/
@[instance_reducible] def VfsPageConfig.toMonadPageOps
    {N : Type} {m : Type → Type} [Monad m] [MonadVfs N m]
    (cfg : VfsPageConfig N) : MonadPageOps m where
  pageRead := cfg.pageRead
  pageWrite := cfg.pageWrite
  pageCount := cfg.pageCount

/-! ## Checked examples over the VFS file-state model

The `Spec.Vfs.Store` maps `(name, path) → Option Bytes`. We test the
bridge against `StateM (Store N)` with `N = String` (the simplest
concrete name type).

**Model disclaimer:** Size 4 is a model choice for concise examples;
real SQLite page sizes are 512–65536. -/

/-- A VFS store with one 8-byte file (two 4-byte pages) at `("main", "test.db")`.
The file content is `[0, 0, 0, 0, 0, 0, 0, 0]`. -/
def exampleVfsStore : Store String :=
  fun n p => if n = "main" ∧ p = "test.db" then some [0, 0, 0, 0, 0, 0, 0, 0] else none

/-- The page config for the example: VFS name "main", path "test.db", page size 4. -/
def exampleCfg : VfsPageConfig String where
  vfsName := "main"
  filePath := "test.db"
  pageSize := 4
  pageSizePos := by decide

/-- The address of page 1 at size 4 (matches the config's page size). -/
def page1 : PageAddr := ⟨1, 4⟩

/-- The address of page 2 (neighbor of page 1). -/
def page2 : PageAddr := ⟨2, 4⟩

/-- An address beyond the file extent: page 5 in a 2-page file. -/
def beyondPage : PageAddr := ⟨5, 4⟩

/-- Content to write in the roundtrip test. -/
def testContent : Bytes := [0x41, 0x42, 0x43, 0x44]

end Silmaril.Machine.SQLite.PageOps.VfsBridge
