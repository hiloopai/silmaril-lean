module

public import Silmaril.SSA.Krishnaswami9BA.Std.FlipAx.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Std.FlipAx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/FlipAx.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

/-- **`flip-swap`, with a variable**: `let b = flip(); r = let b = flip(); r[b̄/b]`, at any
precondition. -/
theorem agreeAt_flipNot9BA (r : CTm9BA (thrD16 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg)
    (P : CAssnD16 (thrD16 𝔸) Γ) :
    AgreeAt9BA (.op SEOpD16.flip .unit r) (.op SEOpD16.flip .unit (flipSwap9BA r)) P :=
  proof_agreeAt_flipNot9BA r P

end Std

end SSA
