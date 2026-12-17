module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRen.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

/-- `J[ρ]`: the renaming in the stoup type, the terms, the type and the effect. -/
noncomputable def CJudg.ren : (j : CJudg T 𝓔) → {Δ : Ctx S} → {ζ : Comp Δ} → MRen j.mark ζ →
    CJudg T 𝓔
  | .reg μ L r P ε, _, _, ρ => .reg μ (L.ren ρ.all) (r.ren ρ) (P.ren ρ.all) (𝓔.ren ρ.all ε)
  | .lab μ L t M, _, _, ρ => .lab μ (L.ren ρ.all) (t.ren ρ) (M.ren ρ.all)
  | .eqReg b L r r' P, _, _, ρ => .eqReg b (L.ren ρ.all) (r.ren ρ) (r'.ren ρ) (P.ren ρ.all)
  | .eqLab b L t t' M, _, _, ρ => .eqLab b (L.ren ρ.all) (t.ren ρ) (t'.ren ρ) (M.ren ρ.all)

/-- The judgement weakened by one variable. -/
noncomputable def CJudg.wk (A : S.Ty) : CJudg T 𝓔 → CJudg T 𝓔
  | .reg μ L r P ε => .reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)
  | .lab μ L t M => .lab μ (L.wk (A := A)) t.wk M.wk
  | .eqReg b L r r' P => .eqReg b (L.wk (A := A)) r.wk r'.wk P.wk
  | .eqLab b L t t' M => .eqLab b (L.wk (A := A)) t.wk t'.wk M.wk

end Ref

end SSA.Vff77e904
