module

public import Silmaril.SSA.KrishnaswamiSyntax.Std.Eff.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Std.Eff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Eff.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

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

end SSA.Interpreted
