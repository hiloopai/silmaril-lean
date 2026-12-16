module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S}

/-- Renaming of a label type. -/
def LTyRD16.ren {l : S.LTy} (L : LTyRD16 I Γ l) (ρ : Ren Γ Δ) : LTyRD16 I Δ l :=
  L.map (I.renEnv ρ) (I.renEnv_smul ρ)

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- `J[ρ]`: the renaming in the stoup type, the terms, the type and the effect. -/
noncomputable def CJudgD16.ren : (j : CJudgD16 T 𝓔) → {Δ : Ctx S} → Ren j.ctx Δ →
    CJudgD16 T 𝓔
  | .reg μ L r P ε, _, ρ => .reg μ (L.ren ρ) (r.ren ρ) (P.ren ρ) (𝓔.ren ρ ε)
  | .lab μ L t M, _, ρ => .lab μ (L.ren ρ) (t.ren ρ) (M.ren ρ)
  | .eqReg b L r r' P, _, ρ => .eqReg b (L.ren ρ) (r.ren ρ) (r'.ren ρ) (P.ren ρ)
  | .eqLab b L t t' M, _, ρ => .eqLab b (L.ren ρ) (t.ren ρ) (t'.ren ρ) (M.ren ρ)

/-- The judgement weakened by one variable. -/
noncomputable def CJudgD16.wk (A : S.Ty) : CJudgD16 T 𝓔 → CJudgD16 T 𝓔
  | .reg μ L r P ε => .reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)
  | .lab μ L t M => .lab μ (L.wk (A := A)) t.wk M.wk
  | .eqReg b L r r' P => .eqReg b (L.wk (A := A)) r.wk r'.wk P.wk
  | .eqLab b L t t' M => .eqLab b (L.wk (A := A)) t.wk t'.wk M.wk

end Ref

end SSA
