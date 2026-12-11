module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.File.Freelist.Trunk.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.File.Freelist.Trunk.Defs

namespace Silmaril.Formats.Sqlite.File.FreelistTrunk

private def owned : ByteArray := include_bytes "../../../Integrity/Ownership/data/owned.db"
private def trunk (bytes : ByteArray) : Option FreelistTrunk := do
  parseFreelistTrunk? (← parse? ⟨bytes⟩) 51

#guard (trunk owned).map (fun t => (t.next, t.leaves.size, t.leaves[0]?)) == some (0, 22, some 53)
#guard trunk (owned.set! (51*512-1) 7) == trunk owned
#guard (trunk (owned.set! (50*512+7) 127)).isNone
#guard (trunk (owned.set! (50*512+11) 51)).isNone

-- A 512-byte trunk has 128 complete words. Of those, 126 can hold
-- leaf IDs, or 120 with the compatibility margin. An odd usable size
-- leaves residual bytes outside the integer array.
private def sample (n : Nat) : FreelistTrunk := ⟨0, (List.range n).toArray⟩
#guard decide (LegacyUnused 512 (sample 120))
#guard !decide (LegacyUnused 512 (sample 121))
#guard decide (Fits 512 (sample 126))
#guard !decide (Fits 511 (sample 126))
#guard !decide (Fits 512 (sample 127))

end Silmaril.Formats.Sqlite.File.FreelistTrunk
