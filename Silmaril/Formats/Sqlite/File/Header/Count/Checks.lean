module

import Silmaril.Formats.Sqlite.File.Header.Count.Thms
meta import Silmaril.Formats.Sqlite.File.Header.Count.Defs

namespace Silmaril.Formats.Sqlite.File.Header

-- The interpreted header of a new SQLite 3.46.1 file after
-- PRAGMA page_size=512; PRAGMA auto_vacuum=INCREMENTAL; CREATE TABLE t(x);
private def fixture : Header :=
  { pageSize := 512, writeVersion := 1, readVersion := 1, reserved := 0,
    changeCounter := 2, rawPageCount := 3, freelistTrunk := 0, freelistCount := 0,
    schemaCookie := 1, schemaFormat := 4, cacheSize := 0, largestRoot := 3,
    encoding := .utf8, userVersion := 0, incrementalVacuum := true, applicationId := 0,
    versionValidFor := 2, sqliteVersion := 3046001 }

#guard fixture.counts? 1536 == some (3, 3)
#guard fixture.counts? 2048 == some (3, 4)
#guard (fixture.counts? 1535).isNone
#guard (fixture.counts? 1024).isNone
#guard (fixture.counts? 0).isNone
#guard (fixture.counts? (512 * 4294967295)).isNone
#guard ({ fixture with rawPageCount := 0 } : Header).counts? 2048 == some (4, 4)
#guard ({ fixture with versionValidFor := 1 } : Header).counts? 2048 == some (4, 4)
#guard ({ fixture with reserved := 32 } : Header).counts? 1536 == some (3, 3)
#guard (({ fixture with reserved := 33 } : Header).counts? 1536).isNone
#guard ({ fixture with pageSize := 65536, reserved := 255 } : Header).counts?
  (65536 * 3) == some (3, 3)

end Silmaril.Formats.Sqlite.File.Header
