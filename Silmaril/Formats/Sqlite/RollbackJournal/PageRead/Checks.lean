module

import Silmaril.Data.IncludeBytes
meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.RollbackJournal.PageRead.Defs
meta import Silmaril.Formats.Sqlite.RollbackJournal.PageRead.Defs

/-! # Sparse observations of a stock single-record journal -/
namespace Silmaril.Formats.Sqlite.RollbackJournal

private def capture : ByteArray := include_bytes "../data/sentinel.bin"

#guard (recognize? capture.size capture).any fun j =>
  j.originalSize? == some 2 && (j.pageRead 0).isNone && (j.pageRead 1).isNone &&
    j.pageRead 2 == some (capture.extract 516 1028).toList && (j.pageRead 3).isNone

end Silmaril.Formats.Sqlite.RollbackJournal
