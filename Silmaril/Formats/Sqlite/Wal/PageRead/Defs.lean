module

public import Silmaril.Formats.Sqlite.Wal.Defs
public import Silmaril.Prelude.Pages.Read.Defs

/-! # One-based observations of the existing SQLite WAL snapshot

Use coherent parameters. As with `Snapshot.page?`, arbitrary end marks and
headers can cause out-of-bounds reads with default values. This projection
does not perform recovery or select a base.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Wal

def Snapshot.pageRead (s : Snapshot) : PageRead := fun p =>
  if s.header.pageSize = 0 then none else (s.page? p).map fun b => b.data.toList

end Silmaril.Formats.Sqlite.Wal
