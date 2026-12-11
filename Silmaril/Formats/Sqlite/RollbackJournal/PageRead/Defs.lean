module

public import Silmaril.Formats.Sqlite.RollbackJournal.Defs
public import Silmaril.Prelude.Pages.Read.Defs

/-! # Sparse page observations of a detached rollback journal

A missing before-image stays missing. The original database size can exceed
the number of recorded pages.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.RollbackJournal

def Journal.pageRead (j : Journal) : PageRead := fun p =>
  (j.page? p).map fun v => v.materialize.toList

end Silmaril.Formats.Sqlite.RollbackJournal
