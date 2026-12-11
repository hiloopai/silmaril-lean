module

import Silmaril.Data.IncludeBytes
meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.Wal.Wire.Profile.Defs
meta import Silmaril.Formats.Sqlite.Wal.Wire.Profile.Defs

/-! # A committed prefix need not end at physical EOF -/
namespace Silmaril.Formats.Sqlite.Wal.Wire

private def spill : ByteArray := include_bytes "../../Fixtures/data/spill.db-wal"
private def trimmed := spill.extract 0 (frameEnd (Header.read spill) 3)

#guard (recognizeWhole? spill.size spill).isSome
#guard (recognizeCommitted? spill.size spill).isNone
#guard (recognizeCommitted? trimmed.size trimmed).isSome
#guard (recognizeCommitted? (trimmed.size - 1) trimmed).isNone
#guard (recognizeCommitted? 32 (spill.extract 0 32)).isNone

end Silmaril.Formats.Sqlite.Wal.Wire
