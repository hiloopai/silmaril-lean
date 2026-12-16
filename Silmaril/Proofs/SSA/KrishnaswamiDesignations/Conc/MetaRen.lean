module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRen.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

theorem LTyR.proof_substS_ofRen (ρ : Ren Γ Δ) : {l : S.LTy} → (L : LTyR I Γ l) →
    L.substS (Subst.ofRen ρ) = L.ren ρ
  | _, .arr A P φ => congrArg (fun P => LTyR.arr A P φ) (Assn.ext fun δ => by
      show P.sat (I.substEnv (Subst.ofRen ρ) δ.1, δ.2) = P.sat (I.renEnv ρ δ.1, δ.2)
      rw [I.substEnv_ofRen])
  | _, .prod L M => congr (congrArg LTyR.prod (proof_substS_ofRen ρ L)) (proof_substS_ofRen ρ M)
  | _, .top => rfl

theorem Assn.proof_wk_eq_ren {A : S.Ty} (P : Assn I Γ) : P.wk (A := A) = P.ren Ren.wk :=
  Assn.ext fun δ => by
    show P.sat δ.1 = P.sat (I.renEnv Ren.wk δ)
    rw [show I.renEnv (Ren.wk (A := A)) δ = δ.1 from I.renEnv_wk δ.1 δ.2]

theorem LTyR.proof_wk_eq_ren {A : S.Ty} : {l : S.LTy} → (L : LTyR I Γ l) →
    L.wk (A := A) = L.ren Ren.wk
  | _, .arr B P φ => congrArg (fun P => LTyR.arr B P φ) (Assn.ext fun δ => by
      show P.sat (δ.1.1, δ.2) = P.sat (I.renEnv Ren.wk δ.1, δ.2)
      rw [show I.renEnv (Ren.wk (A := A)) δ.1 = δ.1.1 from I.renEnv_wk δ.1.1 δ.1.2])
  | _, .prod L M =>
      show LTyR.prod (L.wk (A := A)) M.wk = LTyR.prod (L.ren Ren.wk) (M.ren Ren.wk) from
        congr (congrArg LTyR.prod (proof_wk_eq_ren L)) (proof_wk_eq_ren M)
  | _, .top => rfl

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

theorem CJudg.proof_subst_ofRen : (j : CJudg T 𝓔) → {Δ : Ctx S} → {ζ : Comp Δ} →
    (ρ : MRen j.mark ζ) → j.subst (MSubst.ofRen ρ) = j.ren ρ
  | .reg μ L r P ε, _, _, ρ => by
    show CJudg.reg μ _ _ _ _ = CJudg.reg μ _ _ _ _
    erw [LTyR.proof_substS_ofRen ρ.all L, CTm.subst_ofRen r ρ, Assn.substS_ofRen P ρ.all]
    rfl
  | .lab μ L t M, _, _, ρ => by
    show CJudg.lab μ _ _ _ = CJudg.lab μ _ _ _
    erw [LTyR.proof_substS_ofRen ρ.all L, CTm.subst_ofRen t ρ, LTyR.proof_substS_ofRen ρ.all M]
  | .eqReg b L r r' P, _, _, ρ => by
    show CJudg.eqReg b _ _ _ _ = CJudg.eqReg b _ _ _ _
    erw [LTyR.proof_substS_ofRen ρ.all L, CTm.subst_ofRen r ρ, CTm.subst_ofRen r' ρ,
      Assn.substS_ofRen P ρ.all]
  | .eqLab b L t t' M, _, _, ρ => by
    show CJudg.eqLab b _ _ _ _ = CJudg.eqLab b _ _ _ _
    erw [LTyR.proof_substS_ofRen ρ.all L, CTm.subst_ofRen t ρ, CTm.subst_ofRen t' ρ,
      LTyR.proof_substS_ofRen ρ.all M]

theorem CJudg.proof_wk_eq_ren (A : S.Ty) : (j : CJudg T 𝓔) →
    j.wk A = j.ren (ζ := j.mark.c (A := A)) MRen.wkC
  | .reg μ L r P ε => by
    show CJudg.reg μ _ _ _ _ = CJudg.reg μ _ _ _ _
    rw [LTyR.proof_wk_eq_ren, Assn.proof_wk_eq_ren, 𝓔.wk_eq]
    rfl
  | .lab μ L t M => by
    show CJudg.lab μ _ _ _ = CJudg.lab μ _ _ _
    rw [LTyR.proof_wk_eq_ren, LTyR.proof_wk_eq_ren]
    rfl
  | .eqReg b L r r' P => by
    show CJudg.eqReg b _ _ _ _ = CJudg.eqReg b _ _ _ _
    rw [LTyR.proof_wk_eq_ren, Assn.proof_wk_eq_ren]
    rfl
  | .eqLab b L t t' M => by
    show CJudg.eqLab b _ _ _ _ = CJudg.eqLab b _ _ _ _
    rw [LTyR.proof_wk_eq_ren, LTyR.proof_wk_eq_ren]
    rfl

theorem CJudg.proof_wkG_eq_ren (A : S.Ty) : (j : CJudg T 𝓔) →
    j.wkG A = j.ren (ζ := j.mark.g (A := A)) MRen.wkG
  | .reg μ L r P ε => by
    show CJudg.reg μ _ _ _ _ = CJudg.reg μ _ _ _ _
    rw [LTyR.proof_wk_eq_ren, Assn.proof_wk_eq_ren, 𝓔.wk_eq]
    rfl
  | .lab μ L t M => by
    show CJudg.lab μ _ _ _ = CJudg.lab μ _ _ _
    rw [LTyR.proof_wk_eq_ren, LTyR.proof_wk_eq_ren]
    rfl
  | .eqReg b L r r' P => by
    show CJudg.eqReg b _ _ _ _ = CJudg.eqReg b _ _ _ _
    rw [LTyR.proof_wk_eq_ren, Assn.proof_wk_eq_ren]
    rfl
  | .eqLab b L t t' M => by
    show CJudg.eqLab b _ _ _ _ = CJudg.eqLab b _ _ _ _
    rw [LTyR.proof_wk_eq_ren, LTyR.proof_wk_eq_ren]
    rfl

end Ref

end SSA.Designated
