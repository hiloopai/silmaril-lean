module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRen.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S}

variable {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

theorem CJudgRev.proof_subst_ofRen : (j : CJudgRev T 𝓔) → {Δ : Ctx S} → (ρ : Ren j.ctx Δ) →
    j.subst (Subst.ofRen ρ) = j.ren ρ
  | .reg μ L r P ε, _, ρ => by
    show CJudgRev.reg μ _ _ _ _ = CJudgRev.reg μ _ _ _ _
    rw [LTyR.substS_ofRen ρ L, CTm.subst_ofRen r ρ, Assn.substS_ofRen P ρ]
    rfl
  | .lab μ L t M, _, ρ => by
    show CJudgRev.lab μ _ _ _ = CJudgRev.lab μ _ _ _
    rw [LTyR.substS_ofRen ρ L, CTm.subst_ofRen t ρ, LTyR.substS_ofRen ρ M]
  | .eqReg b L r r' P, _, ρ => by
    show CJudgRev.eqReg b _ _ _ _ = CJudgRev.eqReg b _ _ _ _
    rw [LTyR.substS_ofRen ρ L, CTm.subst_ofRen r ρ, CTm.subst_ofRen r' ρ, Assn.substS_ofRen P ρ]
  | .eqLab b L t t' M, _, ρ => by
    show CJudgRev.eqLab b _ _ _ _ = CJudgRev.eqLab b _ _ _ _
    rw [LTyR.substS_ofRen ρ L, CTm.subst_ofRen t ρ, CTm.subst_ofRen t' ρ, LTyR.substS_ofRen ρ M]

theorem CJudgRev.proof_wk_eq_ren (A : S.Ty) : (j : CJudgRev T 𝓔) →
    j.wk A = j.ren (Δ := A :: j.ctx) Ren.wk
  | .reg μ L r P ε => by
    show CJudgRev.reg μ _ _ _ _ = CJudgRev.reg μ _ _ _ _
    rw [LTyR.wk_eq_ren, Assn.wk_eq_ren, 𝓔.wk_eq]
    rfl
  | .lab μ L t M => by
    show CJudgRev.lab μ _ _ _ = CJudgRev.lab μ _ _ _
    rw [LTyR.wk_eq_ren, LTyR.wk_eq_ren]
  | .eqReg b L r r' P => by
    show CJudgRev.eqReg b _ _ _ _ = CJudgRev.eqReg b _ _ _ _
    rw [LTyR.wk_eq_ren, Assn.wk_eq_ren]
  | .eqLab b L t t' M => by
    show CJudgRev.eqLab b _ _ _ _ = CJudgRev.eqLab b _ _ _ _
    rw [LTyR.wk_eq_ren, LTyR.wk_eq_ren]

end Ref

end SSA
