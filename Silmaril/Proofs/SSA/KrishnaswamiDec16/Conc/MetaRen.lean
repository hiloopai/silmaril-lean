module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S}

theorem LTyRD16.proof_substS_ofRen (ρ : Ren Γ Δ) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    L.substS (Subst.ofRen ρ) = L.ren ρ
  | _, .arr A P φ => congrArg (fun P => LTyRD16.arr A P φ) (AssnD16.ext fun δ => by
      show P.sat (I.substEnv (Subst.ofRen ρ) δ.1, δ.2) = P.sat (I.renEnv ρ δ.1, δ.2)
      rw [I.substEnv_ofRen])
  | _, .prod L M => congr (congrArg LTyRD16.prod (proof_substS_ofRen ρ L)) (proof_substS_ofRen ρ M)
  | _, .top => rfl

theorem AssnD16.proof_wk_eq_ren {A : S.Ty} (P : AssnD16 I Γ) : P.wk (A := A) = P.ren Ren.wk :=
  AssnD16.ext fun δ => by
    show P.sat δ.1 = P.sat (I.renEnv Ren.wk δ)
    rw [show I.renEnv (Ren.wk (A := A)) δ = δ.1 from I.renEnv_wk δ.1 δ.2]

theorem LTyRD16.proof_wk_eq_ren {A : S.Ty} : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    L.wk (A := A) = L.ren Ren.wk
  | _, .arr B P φ => congrArg (fun P => LTyRD16.arr B P φ) (AssnD16.ext fun δ => by
      show P.sat (δ.1.1, δ.2) = P.sat (I.renEnv Ren.wk δ.1, δ.2)
      rw [show I.renEnv (Ren.wk (A := A)) δ.1 = δ.1.1 from I.renEnv_wk δ.1.1 δ.1.2])
  | _, .prod L M =>
      show LTyRD16.prod (L.wk (A := A)) M.wk = LTyRD16.prod (L.ren Ren.wk) (M.ren Ren.wk) from
        congr (congrArg LTyRD16.prod (proof_wk_eq_ren L)) (proof_wk_eq_ren M)
  | _, .top => rfl

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

theorem CJudgD16.proof_subst_ofRen : (j : CJudgD16 T 𝓔) → {Δ : Ctx S} → (ρ : Ren j.ctx Δ) →
    j.subst (Subst.ofRen ρ) = j.ren ρ
  | .reg μ L r P ε, _, ρ => by
    show CJudgD16.reg μ _ _ _ _ = CJudgD16.reg μ _ _ _ _
    rw [LTyRD16.proof_substS_ofRen ρ L, CTmD16.subst_ofRen r ρ, AssnD16.substS_ofRen P ρ]
    rfl
  | .lab μ L t M, _, ρ => by
    show CJudgD16.lab μ _ _ _ = CJudgD16.lab μ _ _ _
    rw [LTyRD16.proof_substS_ofRen ρ L, CTmD16.subst_ofRen t ρ, LTyRD16.proof_substS_ofRen ρ M]
  | .eqReg b L r r' P, _, ρ => by
    show CJudgD16.eqReg b _ _ _ _ = CJudgD16.eqReg b _ _ _ _
    rw [LTyRD16.proof_substS_ofRen ρ L, CTmD16.subst_ofRen r ρ, CTmD16.subst_ofRen r' ρ, AssnD16.substS_ofRen P ρ]
  | .eqLab b L t t' M, _, ρ => by
    show CJudgD16.eqLab b _ _ _ _ = CJudgD16.eqLab b _ _ _ _
    rw [LTyRD16.proof_substS_ofRen ρ L, CTmD16.subst_ofRen t ρ, CTmD16.subst_ofRen t' ρ, LTyRD16.proof_substS_ofRen ρ M]

theorem CJudgD16.proof_wk_eq_ren (A : S.Ty) : (j : CJudgD16 T 𝓔) →
    j.wk A = j.ren (Δ := A :: j.ctx) Ren.wk
  | .reg μ L r P ε => by
    show CJudgD16.reg μ _ _ _ _ = CJudgD16.reg μ _ _ _ _
    rw [LTyRD16.proof_wk_eq_ren, AssnD16.proof_wk_eq_ren, 𝓔.wk_eq]
    rfl
  | .lab μ L t M => by
    show CJudgD16.lab μ _ _ _ = CJudgD16.lab μ _ _ _
    rw [LTyRD16.proof_wk_eq_ren, LTyRD16.proof_wk_eq_ren]
  | .eqReg b L r r' P => by
    show CJudgD16.eqReg b _ _ _ _ = CJudgD16.eqReg b _ _ _ _
    rw [LTyRD16.proof_wk_eq_ren, AssnD16.proof_wk_eq_ren]
  | .eqLab b L t t' M => by
    show CJudgD16.eqLab b _ _ _ _ = CJudgD16.eqLab b _ _ _ _
    rw [LTyRD16.proof_wk_eq_ren, LTyRD16.proof_wk_eq_ren]

end Ref

end SSA
