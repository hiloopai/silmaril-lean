module

import Silmaril.Formats.Sqlite.Record.Stream.Thms
meta import Silmaril.Formats.Sqlite.Record.Stream.Defs

namespace Silmaril.Formats.Sqlite.Record

-- Overlong size varint, two-byte integer zero, then another record.
#guard ((parsePrefix? 5 [128, 3, 2, 0, 0, 2, 8]).map
  (fun (r, rest) => (r.deparse, rest))) == some ([128, 3, 2, 0, 0], [2, 8])
#guard decode? .utf8 (Bytes.ofList [128, 3, 2, 0, 0]) = some #[.integer 0]
#guard decode? .utf8 (Bytes.ofList [2, 8]) = some #[.integer 0]
#guard Write.localWithLimit? 2 [.integer 0] == some [2, 8]
#guard (Write.localWithLimit? 1 [.integer 0]).isNone
#guard (parsePrefix? 3 [2, 8]).isNone
#guard (parsePrefix? 2 [2, 1, 42]).isNone
#guard (parsePrefix? 2 [2, 10]).isNone
#guard (parsePrefix? 0 []).isNone
#guard (parsePrefix? 1 [1]).isSome

-- Structural admission is independent of Unicode projection.
#guard ((parsePrefix? 3 [2, 15, 255]).map (fun pair => pair.1.deparse)) == some [2, 15, 255]
#guard (decodeRaw? (Bytes.ofList [2, 15, 255])).isSome
#guard (decode? .utf8 (Bytes.ofList [2, 15, 255])).isNone

end Silmaril.Formats.Sqlite.Record
