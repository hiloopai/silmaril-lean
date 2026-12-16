module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRen.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- `J[ρ]`: the renaming in the stoup type, the terms, the type and the effect. -/
noncomputable def Graded.CJudg.ren : (j : Graded.CJudg T 𝓔) → {Δ : Ctx S} → {ζ : Comp Δ} → MRen j.mark ζ →
    Graded.CJudg T 𝓔
  | .reg μ L r P ε, _, _, ρ => .reg μ (L.ren ρ.all) (r.ren ρ) (P.ren ρ.all) (𝓔.ren ρ.all ε)
  | .lab μ L t M, _, _, ρ => .lab μ (L.ren ρ.all) (t.ren ρ) (M.ren ρ.all)
  | .eqReg b L r r' P, _, _, ρ => .eqReg b (L.ren ρ.all) (r.ren ρ) (r'.ren ρ) (P.ren ρ.all)
  | .eqLab b L t t' M, _, _, ρ => .eqLab b (L.ren ρ.all) (t.ren ρ) (t'.ren ρ) (M.ren ρ.all)

/-- The judgement weakened by one variable. -/
noncomputable def Graded.CJudg.wk (A : S.Ty) : Graded.CJudg T 𝓔 → Graded.CJudg T 𝓔
  | .reg μ L r P ε => .reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)
  | .lab μ L t M => .lab μ (L.wk (A := A)) t.wk M.wk
  | .eqReg b L r r' P => .eqReg b (L.wk (A := A)) r.wk r'.wk P.wk
  | .eqLab b L t t' M => .eqLab b (L.wk (A := A)) t.wk t'.wk M.wk

/-- The judgement weakened by one ghost variable. -/
noncomputable def Graded.CJudg.wkG (A : S.Ty) : Graded.CJudg T 𝓔 → Graded.CJudg T 𝓔
  | .reg μ L r P ε => .reg μ (L.wk (A := A)) r.wkG P.wk (𝓔.wk ε)
  | .lab μ L t M => .lab μ (L.wk (A := A)) t.wkG M.wk
  | .eqReg b L r r' P => .eqReg b (L.wk (A := A)) r.wkG r'.wkG P.wk
  | .eqLab b L t t' M => .eqLab b (L.wk (A := A)) t.wkG t'.wkG M.wk

end Ref

end SSA
