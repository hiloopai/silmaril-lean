module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRen.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

/-- Renaming of a label type. -/
def LTyR.ren {l : S.LTy} (L : LTyR I Γ l) (ρ : Ren Γ Δ) : LTyR I Δ l :=
  L.map (I.renEnv ρ) (I.renEnv_smul ρ)

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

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

/-- The judgement weakened by one ghost variable. -/
noncomputable def CJudg.wkG (A : S.Ty) : CJudg T 𝓔 → CJudg T 𝓔
  | .reg μ L r P ε => .reg μ (L.wk (A := A)) r.wkG P.wk (𝓔.wk ε)
  | .lab μ L t M => .lab μ (L.wk (A := A)) t.wkG M.wk
  | .eqReg b L r r' P => .eqReg b (L.wk (A := A)) r.wkG r'.wkG P.wk
  | .eqLab b L t t' M => .eqLab b (L.wk (A := A)) t.wkG t'.wkG M.wk

end Ref

end SSA.Designated
