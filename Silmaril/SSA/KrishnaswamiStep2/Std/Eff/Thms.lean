module

public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Std.Eff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Eff.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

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

end SSA.Vff77e904
