module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.File.Header.Integrity.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.File.Header.Integrity.Defs

namespace Silmaril.Formats.Sqlite.File.Header.Raw

private def fixture : ByteArray := include_bytes "../../../Integrity/Ownership/data/owned.db"

private def project (b : ByteArray) := (Raw.read? (View.ofByteArray b)).map toIntegrity

#guard (project fixture).map (fun h => (h.pageSize, h.pageCount, h.freelistTrunk)) ==
  some (512, 66, 51)

-- Projection preserves the wire fields even for an inadmissible combination.
private def changed := (((fixture.set! 16 0).set! 17 1).set! 31 0).set! 67 7

#guard (project changed).map (fun h =>
  (h.pageSizeField, h.pageSize, h.pageCount, h.incrementalVacuum)) == some (1, 65536, 0, 7)

end Silmaril.Formats.Sqlite.File.Header.Raw
