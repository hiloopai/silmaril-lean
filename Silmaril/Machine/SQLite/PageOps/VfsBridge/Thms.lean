module

public import Silmaril.Machine.SQLite.PageOps.VfsBridge.Defs
import Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge

public section

namespace Silmaril.Machine.SQLite.PageOps.VfsBridge

open Silmaril.Machine.SQLite.PageOps
open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SqliteVfs (Bytes)

/-! ## Offset computation -/

/-- Page 1 at size 4 has byte offset 0. -/
theorem page1_offset : page1.offset = 0 :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.page1_offset

/-- Page 2 at size 4 has byte offset 4. -/
theorem page2_offset : page2.offset = 4 :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.page2_offset

/-! ## Read from VFS -/

/-- Reading page 1 returns the first 4 bytes of the file. -/
theorem read_page1 :
    (exampleCfg.pageRead page1 : StateM (Store String) _) exampleVfsStore
    = (.ok [0, 0, 0, 0], exampleVfsStore) :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.read_page1

/-- Reading page 2 returns bytes 4–7 of the file. -/
theorem read_page2 :
    (exampleCfg.pageRead page2 : StateM (Store String) _) exampleVfsStore
    = (.ok [0, 0, 0, 0], exampleVfsStore) :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.read_page2

/-! ## Short read -/

/-- Page 5 on an 8-byte file yields `shortRead`. -/
theorem read_beyond_shortRead :
    ((exampleCfg.pageRead beyondPage : StateM (Store String) _) exampleVfsStore).1
    = .error .shortRead :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.read_beyond_shortRead

/-! ## Invalid page -/

/-- Page 0 yields `invalidPage`. -/
theorem read_page0_invalid :
    ((exampleCfg.pageRead ⟨0, 4⟩ : StateM (Store String) _) exampleVfsStore).1
    = .error .invalidPage :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.read_page0_invalid

/-! ## Wrong page size -/

/-- addr.size ≠ config.pageSize yields `wrongPageSize`. -/
theorem read_wrongSize :
    ((exampleCfg.pageRead ⟨1, 8⟩ : StateM (Store String) _) exampleVfsStore).1
    = .error .wrongPageSize :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.read_wrongSize

/-! ## Write-then-read roundtrip -/

/-- Write then read page 1: returns the written bytes. -/
theorem write_then_read_page1 :
    let writeM := exampleCfg.pageWrite page1 testContent
    let readM := exampleCfg.pageRead page1
    let prog : StateM (Store String) _ := do
      let wr ← writeM
      match wr with
      | .ok () => readM
      | .error e => pure (.error e)
    (prog exampleVfsStore).1 = .ok testContent :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.write_then_read_page1

/-! ## Neighbor isolation -/

/-- Write page 1, read page 2: neighbor preserved. -/
theorem neighbor_preserved_vfs :
    let prog : StateM (Store String) _ := do
      let wr ← exampleCfg.pageWrite page1 testContent
      match wr with
      | .ok () => exampleCfg.pageRead page2
      | .error e => pure (.error e)
    (prog exampleVfsStore).1 = .ok [0, 0, 0, 0] :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.neighbor_preserved_vfs

/-! ## Write errors -/

/-- Write to page 0 yields `invalidPage`. -/
theorem write_page0_invalid :
    ((exampleCfg.pageWrite ⟨0, 4⟩ testContent : StateM (Store String) _) exampleVfsStore).1
    = .error .invalidPage :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.write_page0_invalid

/-- Write with wrong addr.size yields `wrongPageSize`. -/
theorem write_wrongAddrSize :
    ((exampleCfg.pageWrite ⟨1, 8⟩ testContent : StateM (Store String) _) exampleVfsStore).1
    = .error .wrongPageSize :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.write_wrongAddrSize

/-- Write with wrong content length yields `wrongPageSize`. -/
theorem write_wrongContentLen :
    ((exampleCfg.pageWrite page1 [0x41, 0x42] : StateM (Store String) _) exampleVfsStore).1
    = .error .wrongPageSize :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.write_wrongContentLen

/-! ## VFS error propagation -/

/-- Read from a missing file yields `io .invalidHandle`. -/
theorem read_missingFile :
    let badCfg : VfsPageConfig String :=
      { vfsName := "main", filePath := "missing.db", pageSize := 4, pageSizePos := by decide }
    ((badCfg.pageRead page1 : StateM (Store String) _) exampleVfsStore).1
    = .error (.io .invalidHandle) :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.read_missingFile

/-- Write to a missing file yields `io .invalidHandle`. -/
theorem write_missingFile :
    let badCfg : VfsPageConfig String :=
      { vfsName := "main", filePath := "missing.db", pageSize := 4, pageSizePos := by decide }
    ((badCfg.pageWrite page1 testContent : StateM (Store String) _) exampleVfsStore).1
    = .error (.io .invalidHandle) :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.write_missingFile

/-! ## Page count -/

/-- Page count of an 8-byte file with page size 4 is 2. -/
theorem pageCount_ok :
    ((exampleCfg.pageCount 4 : StateM (Store String) _) exampleVfsStore).1
    = .ok 2 :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.pageCount_ok

/-- Page count with wrong pageSize yields `wrongPageSize`. -/
theorem pageCount_wrongSize :
    ((exampleCfg.pageCount 8 : StateM (Store String) _) exampleVfsStore).1
    = .error .wrongPageSize :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.pageCount_wrongSize

/-- Page count with pageSize = 0 yields `invalidPage`. -/
theorem pageCount_zero :
    ((exampleCfg.pageCount 0 : StateM (Store String) _) exampleVfsStore).1
    = .error .invalidPage :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.pageCount_zero

/-- Page count of a missing file yields `io .invalidHandle`. -/
theorem pageCount_missingFile :
    let badCfg : VfsPageConfig String :=
      { vfsName := "main", filePath := "missing.db", pageSize := 4, pageSizePos := by decide }
    ((badCfg.pageCount 4 : StateM (Store String) _) exampleVfsStore).1
    = .error (.io .invalidHandle) :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.pageCount_missingFile

/-! ## Floor-division semantics -/

/-- A 10-byte file with page size 4 has page count 2 (floor: 10/4 = 2). -/
theorem pageCount_floor :
    let partialStore : Store String :=
      fun n p => if n = "main" ∧ p = "test.db"
        then some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        else none
    ((exampleCfg.pageCount 4 : StateM (Store String) _) partialStore).1
    = .ok 2 :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.pageCount_floor

/-! ## Bundled capability (`toMonadPageOps`) -/

/-- Write then read via the bundled capability. -/
theorem bundled_writeReadPoly :
    let ops := exampleCfg.toMonadPageOps (m := StateM (Store String))
    ((@writeReadPoly _ _ ops page1 testContent) exampleVfsStore).1
    = .ok testContent :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.bundled_writeReadPoly

/-- Page count via the bundled capability with matching size. -/
theorem bundled_pageCount_ok :
    let ops := exampleCfg.toMonadPageOps (m := StateM (Store String))
    ((@MonadPageOps.pageCount _ ops 4) exampleVfsStore).1
    = .ok 2 :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.bundled_pageCount_ok

/-- Page count via the bundled capability with wrong size: the `pageSize`
argument is passed through and the mismatch is rejected. -/
theorem bundled_pageCount_wrongSize :
    let ops := exampleCfg.toMonadPageOps (m := StateM (Store String))
    ((@MonadPageOps.pageCount _ ops 8) exampleVfsStore).1
    = .error .wrongPageSize :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.bundled_pageCount_wrongSize

/-- Short read via the bundled capability. -/
theorem bundled_read_beyond :
    let ops := exampleCfg.toMonadPageOps (m := StateM (Store String))
    ((@MonadPageOps.pageRead _ ops beyondPage) exampleVfsStore).1
    = .error .shortRead :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.VfsBridge.bundled_read_beyond

end Silmaril.Machine.SQLite.PageOps.VfsBridge
