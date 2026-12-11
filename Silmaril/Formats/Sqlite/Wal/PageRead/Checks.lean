module

import Silmaril.Data.IncludeBytes
meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.Wal.PageRead.Defs
meta import Silmaril.Formats.Sqlite.Wal.PageRead.Defs

/-! # Compare detached WAL projections with stock checkpoint captures -/
namespace Silmaril.Formats.Sqlite.Wal

private def agrees (wal base checkpoint : ByteArray) : Bool :=
  match recover wal with
  | .log l =>
    let s := l.snapshot wal base
    (List.range (s.size + 2)).all fun p =>
      s.pageRead p == PageRead.ofByteArray s.header.pageSize checkpoint p
  | _ => false

#guard agrees (include_bytes "../Fixtures/data/restart.db-wal")
  (include_bytes "../Fixtures/data/restart.db") (include_bytes "../Fixtures/data/restart.checkpointed.db")

#guard agrees (include_bytes "../Fixtures/data/vacuum.db-wal")
  (include_bytes "../Fixtures/data/vacuum.db") (include_bytes "../Fixtures/data/vacuum.checkpointed.db")

end Silmaril.Formats.Sqlite.Wal
