module

public import Silmaril.Machine.SQLite.PageOps.Defs
import Silmaril.Proofs.Machine.SQLite.PageOps.Roundtrip

public section

namespace Silmaril.Machine.SQLite.PageOps

open Silmaril.Machine.SqliteVfs (Bytes)

/-- After a successful write, reading the same address returns the written content.

Preconditions:
- The page address is valid (number ≥ 1, size > 0).
- The page size matches the store's configured page size.
- The content length equals the page size.
- The page number is within the store's current page count.

This is the fundamental soundness property of the `PageStore` interpreter:
the write path and read path agree on page content. -/
theorem writeRead_roundtrip
    (store : PageStore) (addr : PageAddr) (content : Bytes)
    (hValid : addr.Valid)
    (hSizeMatch : addr.size = store.pageSize)
    (hContentLen : content.length = addr.size)
    (hInRange : addr.number ≤ store.count) :
    ∃ newStore,
      store.writePage addr content = .ok newStore ∧
      newStore.readPage addr = .ok content :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.writeRead_roundtrip store addr content
    hValid hSizeMatch hContentLen hInRange

/-- Reading an absent page yields `shortRead`. -/
theorem readPage_absent :
    exampleStore.readPage ⟨5, 4⟩ = .error .shortRead :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.readPage_absent

/-- Reading with the wrong page size yields `wrongPageSize`. -/
theorem readPage_wrongSize :
    exampleStore.readPage ⟨1, 8⟩ = .error .wrongPageSize :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.readPage_wrongSize

/-- Reading page 0 (invalid 1-based number) yields `invalidPage`. -/
theorem readPage_zero :
    exampleStore.readPage ⟨0, 4⟩ = .error .invalidPage :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.readPage_zero

/-- Writing a buffer of the wrong length yields `wrongPageSize`. -/
theorem writePage_wrongLen :
    exampleStore.writePage exampleAddr [0x41, 0x42] = .error .wrongPageSize :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.writePage_wrongLen

/-- Writing beyond the page count yields `shortRead`. -/
theorem writePage_beyond :
    exampleStore.writePage ⟨5, 4⟩ [0, 0, 0, 0] = .error .shortRead :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.writePage_beyond

/-- The free interpreter's write→read roundtrip returns the written bytes.
`Free.runState` returns `α × PageStore` — per-op errors are carried inside `α`
(here `Except Error Bytes`), not in an outer error layer. -/
theorem writeRead_free_roundtrip :
    let (result, _) := (writeReadProgram exampleAddr exampleContent).runState exampleStore
    result = .ok exampleContent :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.writeRead_free_roundtrip

/-! ## Effect-polymorphic `writeReadPoly` tests

`writeReadPoly` takes `[Monad m] [MonadPageOps m]` and uses only the class
interface — no `PageStore` or `Free` in its signature. These tests show it
produces the same result through two independent paths:
- **Direct:** instantiate at `StateM PageStore` and run.
- **Free + fold:** instantiate at `Free`, build a specification tree,
  then interpret it via `Free.fold` into `StateM PageStore`.

Both return the same `Except Error Bytes`, confirming that `Free.fold` is a
faithful handler for the `MonadPageOps` class. -/

/-- `writeReadPoly` via `StateM PageStore` returns the written bytes. -/
theorem writeReadPoly_stateM :
    ((writeReadPoly exampleAddr exampleContent : StateM PageStore _) exampleStore).1
    = .ok exampleContent :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.writeReadPoly_stateM

/-- `writeReadPoly` via `Free` + `Free.fold` returns the written bytes.
Demonstrates the universal handler: build a specification tree, then
interpret it in any `MonadPageOps` monad. -/
theorem writeReadPoly_free_fold :
    ((writeReadPoly exampleAddr exampleContent : Free (Except Error Bytes)).fold
      (m := StateM PageStore) exampleStore).1
    = .ok exampleContent :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.writeReadPoly_free_fold

/-- Writing page 1 does not affect neighbor page 2. -/
theorem neighbor_preserved :
    match exampleStore.writePage exampleAddr exampleContent with
    | .ok newStore => newStore.readPage neighborAddr = .ok [0, 0, 0, 0]
    | .error _ => False :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.neighbor_preserved

/-- `writeReadPoly` propagates a `shortRead` from a failed write without
attempting the read. -/
theorem writeReadPoly_propagates_shortRead :
    ((writeReadPoly beyondAddr [0, 0, 0, 0] : StateM PageStore _) exampleStore).1
    = .error .shortRead :=
  _root_.Silmaril.Proofs.Machine.SQLite.PageOps.writeReadPoly_propagates_shortRead

end Silmaril.Machine.SQLite.PageOps
