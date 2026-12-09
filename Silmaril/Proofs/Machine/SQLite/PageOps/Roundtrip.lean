module

public import Silmaril.Machine.SQLite.PageOps.Defs

/-! # PageOps roundtrip proof

The write→read roundtrip for the pure `PageStore` interpreter: writing
content to a valid page and then reading it back yields the same content.

Also: checked examples demonstrating short read, wrong page size, and
invalid page errors.
-/

public section

namespace Silmaril.Proofs.Machine.SQLite.PageOps

open Silmaril.Machine.SQLite.PageOps
open Silmaril.Machine.SqliteVfs (Bytes)

/-! ## Helper lemma: writePage succeeds under the stated preconditions -/

private theorem writePage_ok
    (store : PageStore) (addr : PageAddr) (content : Bytes)
    (hValid : addr.Valid)
    (hSizeMatch : addr.size = store.pageSize)
    (hContentLen : content.length = addr.size)
    (hInRange : addr.number ≤ store.count) :
    store.writePage addr content =
      .ok { pageSize := store.pageSize, count := store.count,
            pages := fun k => if k = addr.number then some content else store.pages k } := by
  unfold PageStore.writePage
  simp [hValid, hSizeMatch, hContentLen, Nat.not_lt.mpr hInRange]

/-! ## General roundtrip -/

/-- After a successful write, reading the same address returns the written content. -/
theorem writeRead_roundtrip
    (store : PageStore) (addr : PageAddr) (content : Bytes)
    (hValid : addr.Valid)
    (hSizeMatch : addr.size = store.pageSize)
    (hContentLen : content.length = addr.size)
    (hInRange : addr.number ≤ store.count) :
    ∃ newStore,
      store.writePage addr content = .ok newStore ∧
      newStore.readPage addr = .ok content := by
  refine ⟨_, writePage_ok store addr content hValid hSizeMatch hContentLen hInRange, ?_⟩
  unfold PageStore.readPage
  simp [hValid, hSizeMatch, hContentLen]

/-! ## Checked examples: readPage errors -/

/-- Reading an absent page (number 5 in a 2-page store) yields `shortRead`. -/
theorem readPage_absent :
    exampleStore.readPage ⟨5, 4⟩ = .error .shortRead := rfl

/-- Reading with the wrong page size yields `wrongPageSize`. -/
theorem readPage_wrongSize :
    exampleStore.readPage ⟨1, 8⟩ = .error .wrongPageSize := rfl

/-- Reading page 0 (invalid in SQLite's 1-based numbering) yields `invalidPage`. -/
theorem readPage_zero :
    exampleStore.readPage ⟨0, 4⟩ = .error .invalidPage := rfl

/-! ## Checked examples: writePage errors -/

/-- Writing a buffer of the wrong length yields `wrongPageSize`. -/
theorem writePage_wrongLen :
    exampleStore.writePage exampleAddr [0x41, 0x42] = .error .wrongPageSize := rfl

/-- Writing beyond the page count yields `shortRead` (file too short). -/
theorem writePage_beyond :
    exampleStore.writePage ⟨5, 4⟩ [0, 0, 0, 0] = .error .shortRead := rfl

/-! ## Free interpreter roundtrip -/

/-- Writing `[0x41, 0x42, 0x43, 0x44]` to page 1 of a 2-page store and reading
it back yields the written bytes. Exercises the `Free.runState` interpreter.

`Free.runState` returns `α × PageStore` (no outer error layer — per-op errors
are carried inside `α`, which here is `Except Error Bytes`). -/
theorem writeRead_free_roundtrip :
    let (result, _) := (writeReadProgram exampleAddr exampleContent).runState exampleStore
    result = .ok exampleContent := by
  unfold writeReadProgram exampleAddr exampleContent exampleStore
  simp [Free.runState, PageStore.writePage, PageStore.readPage, PageAddr.Valid, PageStore.uniform]

/-! ## Effect-polymorphic `writeReadPoly` tests

`writeReadPoly` takes `[Monad m] [MonadPageOps m]` and uses only the class
interface — it works identically in `StateM PageStore` (direct) and in
`Free` (specification tree, then interpreted via `Free.fold`). Both paths
are checked below.

The return type is `m (Except Error Bytes)`: per-op errors live inside the
`Except`, not in an outer failure layer. `writeReadPoly` short-circuits on
write failure, propagating the error to the caller without attempting the
read. -/

/-- `writeReadPoly` via `StateM PageStore`: directly interprets page ops
against the pure store. The result component (`.1`) is the per-op
`Except Error Bytes` — there is no outer error layer. -/
theorem writeReadPoly_stateM :
    ((writeReadPoly exampleAddr exampleContent : StateM PageStore _) exampleStore).1
    = .ok exampleContent := rfl

/-- `writeReadPoly` via `Free` + `fold`: builds a specification tree (using
the `MonadPageOps Free` instance), then `Free.fold` interprets it through
the `MonadPageOps (StateM PageStore)` instance. Same result. -/
theorem writeReadPoly_free_fold :
    ((writeReadPoly exampleAddr exampleContent : Free (Except Error Bytes)).fold
      (m := StateM PageStore) exampleStore).1
    = .ok exampleContent := rfl

/-! ## Neighbor page isolation -/

/-- Writing page 1 does not affect neighbor page 2: the neighbor retains its
original content. This is the basic frame property of the pure store —
only the addressed page changes. -/
theorem neighbor_preserved :
    match exampleStore.writePage exampleAddr exampleContent with
    | .ok newStore => newStore.readPage neighborAddr = .ok [0, 0, 0, 0]
    | .error _ => False := rfl

/-! ## Short read propagation through writeReadPoly -/

/-- `writeReadPoly` propagates a write-side `shortRead` without attempting the
read. Page 5 is beyond the 2-page store; the error reaches the caller intact. -/
theorem writeReadPoly_propagates_shortRead :
    ((writeReadPoly beyondAddr [0, 0, 0, 0] : StateM PageStore _) exampleStore).1
    = .error .shortRead := rfl

/-! ## VFS error adapter -/

/-- The VFS fill-error adapter maps each variant correctly. -/
example : Error.ofFillError .shortRead = .shortRead := rfl
example : Error.ofFillError .wrongLength = .wrongPageSize := rfl
example : Error.ofFillError .invalidPage = .invalidPage := rfl
example : Error.ofFillError .unavailableSlot = .invalidPage := rfl
example : Error.ofFillError (.vfs .ioRead) = .io .ioRead := rfl

end Silmaril.Proofs.Machine.SQLite.PageOps
