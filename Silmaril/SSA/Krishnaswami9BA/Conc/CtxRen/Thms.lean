module

public import Silmaril.SSA.Krishnaswami9BA.Conc.CtxRen.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.CtxRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxRen.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

namespace CCtx9BA

variable {T : ThrModelD16 I} {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}

/-- **Plugging commutes with renaming.** -/
theorem plug_ren : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (C : CCtx9BA T Γ' ξ' l' Γ ξ l P) →
    (r : CTm9BA T Γ' ξ' l' .reg) → {Δ : Ctx S} → {ζ : Comp Δ} → (ρ : MRen ξ ζ) →
    (C.plug r).ren ρ = (C.ren ρ).plug (r.ren (C.renHole ρ)) :=
  @proof_plug_ren 𝔸 _ _ S W _ I T Γ' ξ' l'

end CCtx9BA

end Ref

end SSA
