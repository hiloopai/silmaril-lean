module

import Silmaril.Data.IncludeBytes
meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.RollbackJournal.Defs
meta import Silmaril.Formats.Sqlite.RollbackJournal.Defs

/-! # Detached stock journal captures and explicitly synthetic variations -/
namespace Silmaril.Formats.Sqlite.RollbackJournal

private def sentinel : ByteArray := include_bytes "data/sentinel.bin"
private def spill : ByteArray := include_bytes "data/spill.bin"
private def active := spill.extract 0 16392
private def single := spill.extract 0 1032

private def check (b : ByteArray) : Option Journal := recognize? b.size b

private def pages (b : ByteArray) : Option (List Nat) :=
  (check b).map fun j => j.records.map (·.number)

#guard ((Raw.mk sentinel).header? 0).map (·.count) == some toEnd
#guard pages sentinel == some [2]
#guard ((check sentinel).bind (·.originalSize?)) == some 2
#guard ((check sentinel).bind (·.page? 1)).isNone
#guard (((check sentinel).bind (·.page? 2)).map (·.materialize.data.toList)) ==
  some (sentinel.extract 516 1028).toList
#guard (recognize? 1031 sentinel).isNone
#guard (check (sentinel.extract 0 1031)).isNone
#guard (check (sentinel.set! (516 + 312) 0)).isNone -- sampled
#guard (check (sentinel.set! (516 + 313) 0)).isSome -- unsampled
#guard (check (sentinel.set! 515 0)).isNone
#guard (check (sentinel.set! 515 3)).isNone
#guard (check (sentinel.set! 26 3)).isNone -- invalid page size
#guard (check (sentinel.set! 22 3)).isNone -- invalid sector
#guard (check (sentinel.set! 28 1)).isNone -- nonzero sector padding
#guard (check (sentinel.set! 11 0xfe)).isNone -- huge literal count
#guard checksum 0xffffffff (File.View.ofByteArray ⟨Array.replicate 512 1⟩) == 1

-- The last header in the captured spill was not activated.
#guard ((Raw.mk spill).header? 16896).map (·.signature) == some (List.replicate 8 0)
#guard (check spill).isNone
#guard pages active == some (List.range' 3 11)
#guard ((check active).map fun j => j.segments.length) == some 11
#guard (check (active.set! 1032 1)).isNone -- inter-segment gap
#guard (check (active.set! (1536 + 19) 15)).isNone -- original size changed
#guard (check (active.set! (1536 + 515) 3)).isNone -- duplicate across segments
#guard pages ((single.set! 11 0).extract 0 512) == some []
#guard (check (single.set! 11 0)).isNone

-- A child-journal footer with the stock pending-byte marker, signed sum
-- and 13-byte name. Both direct and sector-aligned placement are possible.
private def footer : ByteArray :=
  ⟨#[0,0x20,0,1]⟩ ++ "x-mj0123459ab".toUTF8 ++ ⟨#[0,0,0,13, 0,0,3,0xa7] ++ magic.toArray⟩

#guard pages (single ++ footer) == some [3]
#guard pages (spill.extract 0 1536 ++ footer) == some [3]
#guard nameSum [0xff, 0x80] == 0xffffff7f
#guard !validName "x-mj0123458ab".toUTF8.toList
#guard (check (sentinel ++ footer)).isNone
#guard (check (single ++ footer.set! 3 0)).isNone
#guard (check (single ++ footer.set! 20 12)).isNone
#guard (check (single ++ footer.set! 24 0)).isNone
#guard (check (single ++ footer.set! 32 0)).isNone

end Silmaril.Formats.Sqlite.RollbackJournal
