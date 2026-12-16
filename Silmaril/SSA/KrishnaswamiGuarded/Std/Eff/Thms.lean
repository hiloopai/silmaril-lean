module

public import Silmaril.SSA.KrishnaswamiGuarded.Std.Eff.Defs
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Std.Eff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Eff.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA.Guarded

open _root_.SSA.Ref

open SC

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

end SSA.Guarded
