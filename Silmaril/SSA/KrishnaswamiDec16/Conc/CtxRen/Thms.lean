module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.CtxRen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.CtxRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxRen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

namespace CCtxD16

variable {T : ThrModelD16 I} {Γ' : Ctx S} {l' : S.LTy}

/-- **Plugging commutes with renaming.** -/
theorem plug_ren : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (C : CCtxD16 T Γ' l' Γ l P) →
    (r : CTmD16 T Γ' l' .reg) → {Δ : Ctx S} → (ρ : Ren Γ Δ) →
    (C.plug r).ren ρ = (C.ren ρ).plug (r.ren (C.renHole ρ)) :=
  @proof_plug_ren 𝔸 _ _ S W _ I T Γ' l'

end CCtxD16

end Ref

end SSA
