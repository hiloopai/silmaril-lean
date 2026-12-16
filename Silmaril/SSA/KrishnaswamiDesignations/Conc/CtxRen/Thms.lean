module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.CtxRen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.CtxRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/CtxRen.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

namespace CCtx

variable {T : ThrModel I 𝒩} {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}

/-- **Plugging commutes with renaming.** -/
theorem plug_ren : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (C : CCtx T Γ' ξ' l' Γ ξ l P) →
    (r : CTm T Γ' ξ' l' .reg) → {Δ : Ctx S} → {ζ : Comp Δ} → (ρ : MRen ξ ζ) →
    (C.plug r).ren ρ = (C.ren ρ).plug (r.ren (C.renHole ρ)) :=
  @proof_plug_ren 𝔸 _ _ S 𝒟 𝒩 W _ I T Γ' ξ' l'

end CCtx

end Ref

end SSA.Designated
