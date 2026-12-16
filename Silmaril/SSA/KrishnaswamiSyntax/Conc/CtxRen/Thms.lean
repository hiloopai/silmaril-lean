module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.CtxRen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Conc.CtxRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/CtxRen.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 S W}

namespace CCtx

variable {T : ThrModel I} {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}

/-- **Plugging commutes with renaming.** -/
theorem plug_ren : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (C : CCtx T Γ' ξ' l' Γ ξ l P) →
    (r : CTm T Γ' ξ' l' .reg) → {Δ : Ctx S} → {ζ : Comp Δ} → (ρ : MRen ξ ζ) →
    (C.plug r).ren ρ = (C.ren ρ).plug (r.ren (C.renHole ρ)) :=
  @proof_plug_ren 𝔸 _ _ S W _ I T Γ' ξ' l'

end CCtx

end Ref

end SSA.Interpreted
