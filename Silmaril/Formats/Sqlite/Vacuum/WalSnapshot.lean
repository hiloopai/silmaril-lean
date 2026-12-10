module

public import Silmaril.Formats.Sqlite.Vacuum.Admission
public import Silmaril.Formats.Sqlite.Wal.Defs

/-! Offline input adapter. The caller must supply a consistent, immutable
checkpoint base and log from the same database generation. No WAL-index
read mark, live writer or checkpointer is involved. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

open Silmaril.Formats

/-- Materialize the last committed snapshot through the shared recovery
reader. Only the private copy changes journal format, so it can go through
the ordinary checked INTO pipeline. Damaged WAL headers fail closed. -/
def walSource (base wal : Bytes) : Except Error Bytes := do
  let image ← fromOption .malformed (File.parse? base)
  let size := image.header.pageSize
  require (image.header.readVersion == 2 && image.header.writeVersion == 2)
    (.unsupported "expected a WAL-mode checkpoint base")
  let bytes ← match Wal.recover wal.data with
    | .absent =>
        require (wal.length == 0) (.unsupported "short WAL header")
        pure base.data
    | .ignored => throw .malformed
    | .cantOpen => throw (.unsupported "unsupported WAL version")
    | .log log =>
        require (log.header.pageSize == size) .malformed
        let snapshot := log.snapshot wal.data base.data
        -- Bound allocation by physical evidence before building a page list.
        require (snapshot.size ≤ image.physicalPageCount + log.lastCommit) .malformed
        fromOption .malformed snapshot.image?
  let committed ← fromOption .malformed (File.parse? ⟨bytes⟩)
  require (committed.header.pageSize == size && committed.header.readVersion == 2 &&
    committed.header.writeVersion == 2 && committed.pageCount == committed.physicalPageCount)
    .malformed
  pure ⟨(bytes.set! 18 1).set! 19 1⟩

end Silmaril.Formats.Sqlite.Vacuum
