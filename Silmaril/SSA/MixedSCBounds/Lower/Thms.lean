module

public import Silmaril.SSA.MixedSCBounds.Lower.Defs
import Silmaril.Proofs.SSA.MixedSCBounds.Lower

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- S1 of cas.md §2.2. The last entry always has a free successor.
Histories need not be chains. -/
theorem strong_below : Below (strong 𝔸) (Atomic.mach 𝔸) :=
  Proofs.SSA.MixedSCBounds.strong_below

end Silmaril.SSA.MixedSCBounds
