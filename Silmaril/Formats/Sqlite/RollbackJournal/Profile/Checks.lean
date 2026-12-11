module

import Silmaril.Data.IncludeBytes
meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.RollbackJournal.Profile.Defs
meta import Silmaril.Formats.Sqlite.RollbackJournal.Profile.Defs

/-! # Coverage is a separate check, independent of record ordering -/
namespace Silmaril.Formats.Sqlite.RollbackJournal

private def sparse : ByteArray := include_bytes "../data/sentinel.bin"

-- Synthetic duplicate payloads, numbered 2 then 1. Page checksums do not
-- cover page numbers. Coverage alone cannot establish genuine before-images.
private def dense : ByteArray := sparse ++ (sparse.extract 512 1032).set! 3 1

#guard (recognize? sparse.size sparse).isSome
#guard (recognizeDense? sparse.size sparse).isNone
#guard (recognizeDense? dense.size dense).any fun j => j.records.map (·.number) == [2, 1]
#guard (recognizeDense? dense.size (dense.set! 1035 2)).isNone
#guard (recognizeDense? (dense.size - 1) dense).isNone

end Silmaril.Formats.Sqlite.RollbackJournal
