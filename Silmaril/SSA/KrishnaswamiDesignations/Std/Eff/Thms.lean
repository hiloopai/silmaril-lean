module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Eff.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Std.Eff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Eff.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- **The effect algebra of the standard model is right about its actions**: `read` is
read-only, and `read`, `write`, `alloc` and `free` are deterministic. -/
theorem eff_actValid : (eff 𝔸).ActValid :=
  proof_eff_actValid 𝔸

end SC.Std

end SSA.Designated
