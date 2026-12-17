module

public import Silmaril.Machine.SQLite.PageOps.VfsBridge.Defs

/-! # VfsBridge proofs

Checked tests for the VFS-backed page interpreter. All examples run
against `StateM (Store String)` — the pure byte-file model from
`Spec.Vfs`.

Tests cover:
- **Offset computation**: page 1 reads at byte 0, page 2 at byte 4.
- **Read-after-write roundtrip**: write then read the same page.
- **Neighbor isolation**: writing page 1 does not affect page 2.
- **Short read**: reading beyond the file extent.
- **Invalid page**: page number 0.
- **Wrong page size**: addr.size ≠ config.pageSize.
- **Wrong write length**: content length ≠ config.pageSize.
- **VFS error propagation**: reading from a missing file.
- **Page count**: matching size, wrong size, zero size, floor division.
- **Bundled capability**: roundtrip and pageCount via `toMonadPageOps`.

**Model disclaimer:** Size 4 is a model choice; real SQLite pages are
512–65536. -/

public section

namespace Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge

open Silmaril.Machine.SQLite.PageOps
open Silmaril.Machine.SQLite.PageOps.VfsBridge
open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SqliteVfs (Bytes)

/-! ## Offset computation -/

/-- Page 1 at size 4 has byte offset 0. -/
theorem page1_offset : page1.offset = 0 := rfl

/-- Page 2 at size 4 has byte offset 4. -/
theorem page2_offset : page2.offset = 4 := rfl

/-- Page 5 at size 4 has byte offset 16. -/
theorem beyondPage_offset : beyondPage.offset = 16 := rfl

/-! ## Read from VFS file-state model -/

/-- Reading page 1 returns the first 4 bytes of the file. -/
theorem read_page1 :
    (exampleCfg.pageRead page1 : StateM (Store String) _) exampleVfsStore
    = (.ok [0, 0, 0, 0], exampleVfsStore) := rfl

/-- Reading page 2 returns bytes 4–7 of the file. -/
theorem read_page2 :
    (exampleCfg.pageRead page2 : StateM (Store String) _) exampleVfsStore
    = (.ok [0, 0, 0, 0], exampleVfsStore) := rfl

/-! ## Short read (page beyond file extent) -/

/-- Reading page 5 (byte offset 16) on an 8-byte file yields `shortRead`.
The VFS returns `.shortRead _` which `acceptReply` maps to `.error .shortRead`. -/
theorem read_beyond_shortRead :
    ((exampleCfg.pageRead beyondPage : StateM (Store String) _) exampleVfsStore).1
    = .error .shortRead := rfl

/-! ## Invalid page address -/

/-- Reading page 0 yields `invalidPage` without a VFS call. -/
theorem read_page0_invalid :
    ((exampleCfg.pageRead ⟨0, 4⟩ : StateM (Store String) _) exampleVfsStore).1
    = .error .invalidPage := rfl

/-! ## Wrong page size in address -/

/-- Reading with addr.size = 8 when config.pageSize = 4 yields `wrongPageSize`. -/
theorem read_wrongSize :
    ((exampleCfg.pageRead ⟨1, 8⟩ : StateM (Store String) _) exampleVfsStore).1
    = .error .wrongPageSize := rfl

/-! ## Write then read roundtrip through VFS -/

/-- Write `[0x41, 0x42, 0x43, 0x44]` to page 1, then read it back:
the VFS store updates and the read returns the written bytes. -/
theorem write_then_read_page1 :
    let writeM := exampleCfg.pageWrite page1 testContent
    let readM := exampleCfg.pageRead page1
    let prog : StateM (Store String) _ := do
      let wr ← writeM
      match wr with
      | .ok () => readM
      | .error e => pure (.error e)
    (prog exampleVfsStore).1 = .ok testContent := rfl

/-! ## Neighbor isolation through VFS -/

/-- Write to page 1, then read page 2: the neighbor is unaffected. -/
theorem neighbor_preserved_vfs :
    let prog : StateM (Store String) _ := do
      let wr ← exampleCfg.pageWrite page1 testContent
      match wr with
      | .ok () => exampleCfg.pageRead page2
      | .error e => pure (.error e)
    (prog exampleVfsStore).1 = .ok [0, 0, 0, 0] := rfl

/-! ## Write errors -/

/-- Writing page 0 yields `invalidPage`. -/
theorem write_page0_invalid :
    ((exampleCfg.pageWrite ⟨0, 4⟩ testContent : StateM (Store String) _) exampleVfsStore).1
    = .error .invalidPage := rfl

/-- Writing with wrong addr.size yields `wrongPageSize`. -/
theorem write_wrongAddrSize :
    ((exampleCfg.pageWrite ⟨1, 8⟩ testContent : StateM (Store String) _) exampleVfsStore).1
    = .error .wrongPageSize := rfl

/-- Writing a 2-byte buffer when pageSize = 4 yields `wrongPageSize`. -/
theorem write_wrongContentLen :
    ((exampleCfg.pageWrite page1 [0x41, 0x42] : StateM (Store String) _) exampleVfsStore).1
    = .error .wrongPageSize := rfl

/-! ## VFS error propagation -/

/-- Reading from a file that doesn't exist in the VFS store yields `io .invalidHandle`.
The VFS store returns `.error .invalidHandle`; `acceptReply` maps it to `.io .invalidHandle`. -/
theorem read_missingFile :
    let badCfg : VfsPageConfig String :=
      { vfsName := "main", filePath := "missing.db", pageSize := 4, pageSizePos := by decide }
    ((badCfg.pageRead page1 : StateM (Store String) _) exampleVfsStore).1
    = .error (.io .invalidHandle) := rfl

/-- Writing to a missing file yields `io .invalidHandle`. -/
theorem write_missingFile :
    let badCfg : VfsPageConfig String :=
      { vfsName := "main", filePath := "missing.db", pageSize := 4, pageSizePos := by decide }
    ((badCfg.pageWrite page1 testContent : StateM (Store String) _) exampleVfsStore).1
    = .error (.io .invalidHandle) := rfl

/-! ## Page count -/

/-- The page count of an 8-byte file with page size 4 is 2. -/
theorem pageCount_ok :
    ((exampleCfg.pageCount 4 : StateM (Store String) _) exampleVfsStore).1
    = .ok 2 := rfl

/-- Page count with wrong pageSize (8 ≠ config's 4) yields `wrongPageSize`
before any VFS I/O. -/
theorem pageCount_wrongSize :
    ((exampleCfg.pageCount 8 : StateM (Store String) _) exampleVfsStore).1
    = .error .wrongPageSize := rfl

/-- Page count with pageSize = 0 yields `invalidPage`. -/
theorem pageCount_zero :
    ((exampleCfg.pageCount 0 : StateM (Store String) _) exampleVfsStore).1
    = .error .invalidPage := rfl

/-- Page count of a missing file yields `io .invalidHandle`. -/
theorem pageCount_missingFile :
    let badCfg : VfsPageConfig String :=
      { vfsName := "main", filePath := "missing.db", pageSize := 4, pageSizePos := by decide }
    ((badCfg.pageCount 4 : StateM (Store String) _) exampleVfsStore).1
    = .error (.io .invalidHandle) := rfl

/-! ## Floor-division semantics for partial trailing pages -/

/-- A 10-byte file with page size 4 has page count 2 (floor division:
10 / 4 = 2, the partial trailing 2 bytes are not counted). -/
theorem pageCount_floor :
    let partialStore : Store String :=
      fun n p => if n = "main" ∧ p = "test.db"
        then some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]  -- 10 bytes
        else none
    ((exampleCfg.pageCount 4 : StateM (Store String) _) partialStore).1
    = .ok 2 := rfl

/-! ## Bundled capability (`toMonadPageOps`)

These tests use `MonadPageOps.pageRead`, `MonadPageOps.pageWrite` and
`MonadPageOps.pageCount` through the bundled record from
`VfsPageConfig.toMonadPageOps`, confirming that the bundling preserves
the contract (including the `pageSize` argument to `pageCount`). -/

/-- Write then read page 1 via the bundled `MonadPageOps` capability.
Uses `writeReadPoly` from PageOps.Defs, which is effect-polymorphic
over `[Monad m] [MonadPageOps m]`. -/
theorem bundled_writeReadPoly :
    let ops := exampleCfg.toMonadPageOps (m := StateM (Store String))
    ((@writeReadPoly _ _ ops page1 testContent) exampleVfsStore).1
    = .ok testContent := rfl

/-- Page count via the bundled capability with the matching page size. -/
theorem bundled_pageCount_ok :
    let ops := exampleCfg.toMonadPageOps (m := StateM (Store String))
    ((@MonadPageOps.pageCount _ ops 4) exampleVfsStore).1
    = .ok 2 := rfl

/-- Page count via the bundled capability with a wrong page size. The
`pageSize` argument is passed through (not dropped), and the mismatch
is rejected with `.wrongPageSize`. -/
theorem bundled_pageCount_wrongSize :
    let ops := exampleCfg.toMonadPageOps (m := StateM (Store String))
    ((@MonadPageOps.pageCount _ ops 8) exampleVfsStore).1
    = .error .wrongPageSize := rfl

/-- Short read via the bundled capability. -/
theorem bundled_read_beyond :
    let ops := exampleCfg.toMonadPageOps (m := StateM (Store String))
    ((@MonadPageOps.pageRead _ ops beyondPage) exampleVfsStore).1
    = .error .shortRead := rfl

end Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge
