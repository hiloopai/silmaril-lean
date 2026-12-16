module

public import Silmaril.SSA.Krishnaswami.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRen.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S}

variable {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

/-- `J[ρ]`: the renaming in the stoup type, the terms, the type and the effect. -/
noncomputable def CJudgRev.ren : (j : CJudgRev T 𝓔) → {Δ : Ctx S} → Ren j.ctx Δ →
    CJudgRev T 𝓔
  | .reg μ L r P ε, _, ρ => .reg μ (L.ren ρ) (r.ren ρ) (P.ren ρ) (𝓔.ren ρ ε)
  | .lab μ L t M, _, ρ => .lab μ (L.ren ρ) (t.ren ρ) (M.ren ρ)
  | .eqReg b L r r' P, _, ρ => .eqReg b (L.ren ρ) (r.ren ρ) (r'.ren ρ) (P.ren ρ)
  | .eqLab b L t t' M, _, ρ => .eqLab b (L.ren ρ) (t.ren ρ) (t'.ren ρ) (M.ren ρ)

/-- The judgement weakened by one variable. -/
noncomputable def CJudgRev.wk (A : S.Ty) : CJudgRev T 𝓔 → CJudgRev T 𝓔
  | .reg μ L r P ε => .reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)
  | .lab μ L t M => .lab μ (L.wk (A := A)) t.wk M.wk
  | .eqReg b L r r' P => .eqReg b (L.wk (A := A)) r.wk r'.wk P.wk
  | .eqLab b L t t' M => .eqLab b (L.wk (A := A)) t.wk t'.wk M.wk

end Ref

end SSA
