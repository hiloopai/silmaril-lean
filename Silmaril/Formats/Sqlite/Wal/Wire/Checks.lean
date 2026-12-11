module

import Silmaril.Data.IncludeBytes
meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.Wal.Wire.Defs
meta import Silmaril.Formats.Sqlite.Wal.Wire.Defs

/-! # Evaluated checks over pinned SQLite captures and one big-endian vector -/
namespace Silmaril.Formats.Sqlite.Wal.Wire

private def commits : ByteArray := include_bytes "../Fixtures/data/commit.db-wal"
private def restart : ByteArray := include_bytes "../Fixtures/data/restart.db-wal"
private def spill : ByteArray := include_bytes "../Fixtures/data/spill.db-wal"

private def before? (b : ByteArray) (k : Nat) : Option Nat :=
  (recognize? b.size b).bind fun l => transaction? b l k

#guard (recognizeWhole? commits.size commits).isSome
#guard (recognize? (commits.size - 1) commits).isNone
#guard (List.range 6).map (before? commits) == [none, none, some 0, some 2, some 3, none]
#guard (recognizeWhole? spill.size spill).isSome && (before? spill 4).isNone
#guard (Raw.frame? ⟨restart⟩ 2).isSome && (before? restart 2).isNone
#guard (recognizeWhole? restart.size restart).isNone
#guard (Raw.frame? ⟨commits⟩ 0).isNone
#guard ((Raw.frame? ⟨commits⟩ 2).map (·.page.materialize.data.toList)) ==
  some (framePage commits (Header.read commits) 2).toList

private def torn := commits.extract 0 (commits.size - 1)
#guard (Raw.frame? ⟨torn⟩ 4).isNone && (Raw.residue ⟨torn⟩).size == 535
#guard before? torn 3 == some 2 && (recognizeWhole? torn.size torn).isNone
#guard (recognizeWhole? 32 (commits.extract 0 32)).isSome
#guard (recognize? 32 (commits.extract 0 31)).isNone
#guard (Raw.residue ⟨commits.extract 0 31⟩).size == 31

-- Big-endian checksum inputs, one commit on page 1, 512 zero payload bytes.
private def big : ByteArray :=
  ⟨#[0x37,0x7f,0x06,0x83, 0,0x2d,0xe2,0x18, 0,0,2,0, 0,0,0,0,
     0,0,0,1, 0,0,0,2, 0x16,0x04,0xca,0xd8, 0xbc,0xdd,0xa4,0x93,
     0,0,0,1, 0,0,0,1, 0,0,0,1, 0,0,0,2, 0x25,0x71,0x83,0x3c, 0xb8,0xf5,0x1e,0x1c] ++
    Array.replicate 512 0⟩

#guard before? big 1 == some 0
#guard (recognize? big.size (big.set! 3 0x82)).isNone
#guard (recognizeWhole? big.size (big.set! 56 1)).isNone
#guard (recognizeWhole? big.size (big.set! 35 0)).isNone

end Silmaril.Formats.Sqlite.Wal.Wire
