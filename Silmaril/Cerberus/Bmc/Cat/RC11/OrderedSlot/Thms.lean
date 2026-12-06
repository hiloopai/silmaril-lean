module

public import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Defs
import Silmaril.Proofs.Cerberus.Bmc.Cat.RC11.OrderedSlot
import Silmaril.Cerberus.Bmc.Cat.RC11.Thms

public section

namespace Silmaril.Cerberus.Bmc.Cat.RC11

variable {n : Nat} {η : Env n} {r w : Fin n}

theorem LatestWrite.unique {j : Fin n} (a : LatestWrite η r w) (b : LatestWrite η r j) : w = j :=
  latestUniqueProof a b

/-- The existing `sb;rf` and coherence checks exclude future and stale RF.
The latest source is not assumed by the base typing/order obligations. -/
theorem ReadChecks.rf_iff_latest (h : ReadChecks η) (slot : OrderedSlot η) (read : ReadSources η r) :
    η.rel .rf w r = true ↔ LatestWrite η r w := rfIffProof h slot read

/-- Specialize the real pinned local RC11 program, not a replacement CAT
program. This implies neither acceptance nor upstream translation parity. -/
theorem rf_iff_latest (slot : OrderedSlot η) (read : ReadSources η r) {bits : List Bool}
    (run : program.evalChecks η = .ok bits) (accept : bits.all id = true) :
    η.rel .rf w r = true ↔ LatestWrite η r w := (readChecks η run accept).rf_iff_latest slot read

end Silmaril.Cerberus.Bmc.Cat.RC11
