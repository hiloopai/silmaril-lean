module

public import Silmaril.Formats.Sqlite.RollbackJournal.PageRead.Defs
public import Silmaril.Prelude.Recognizer.Defs

/-! # Full original-page coverage in a SQLite rollback journal

A normal rollback journal can be sparse. This opt-in profile asks for all
original page numbers, without asserting any provenance for their contents.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.RollbackJournal

def Dense (b : ByteArray) (j : Journal) : Prop :=
  Valid b j ∧ ∃ n, j.originalSize? = some n ∧ PageRead.HasCount j.pageRead n

/-- Compare counts only after validating range and global uniqueness.
Never enumerate the untrusted original database size. -/
def recognizeDense? (maxBytes : Nat) (b : ByteArray) : Option Journal :=
  (recognize? maxBytes b).filter fun j => j.originalSize? == some j.records.length

def denseProfile : Recognizer.Profile Valid := ⟨Dense, fun _ _ h => h.1⟩

end Silmaril.Formats.Sqlite.RollbackJournal
