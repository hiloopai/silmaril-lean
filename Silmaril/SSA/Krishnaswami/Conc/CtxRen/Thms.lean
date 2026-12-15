module

public import Silmaril.SSA.Krishnaswami.Conc.CtxRen.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.CtxRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxRen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

namespace CCtx

variable {T : ThrModel I} {Γ' : Ctx S} {l' : S.LTy}

/-- **Plugging commutes with renaming.** -/
theorem plug_ren : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (C : CCtx T Γ' l' Γ l P) →
    (r : CTm T Γ' l' .reg) → {Δ : Ctx S} → (ρ : Ren Γ Δ) →
    (C.plug r).ren ρ = (C.ren ρ).plug (r.ren (C.renHole ρ)) :=
  @proof_plug_ren 𝔸 _ _ S W _ I T Γ' l'

end CCtx

end Ref

end SSA
