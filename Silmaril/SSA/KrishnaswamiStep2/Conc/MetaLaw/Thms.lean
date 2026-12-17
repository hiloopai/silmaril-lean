module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaSubst.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.MetaLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLaw.lean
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
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

local macro "side_frame" : tactic =>
  `(tactic| first
    | assumption
    | (intro γ hne
       apply_assumption
       first
         | exact Assn.nonempty_of_star hne
         | exact Assn.nonempty_of_star_frame hne))

/-- A typing of a region after a substitution, as an image. -/
theorem CJudg.SubstImage.reg {Ty : CJudg T 𝓔 → Prop} {Γ Δ : Ctx S} {ζ : Comp Δ} {ξ : Comp Γ}
    {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (σ : MSubst ξ ζ)
    (h : Ty (.reg μ L r P ε)) :
    CJudg.SubstImage Ty (.reg μ (L.substS σ.all) (r.subst σ) (P.substS σ.all) (𝓔.subst σ.all ε)) :=
  CJudg.SubstImage.proof_reg σ h

local macro "law_subst" : tactic =>
  `(tactic| simp only [CTm.subst, CTm.subst_wk, CTm.subst_wkG, CTm.subst_gsubst₁,
      CTm.subst_subst₁, CTm.subst_ren_swap,
      CTm.subst_ren_wk_lift, Assn.substS_ren_wk_lift, Tm.subst_wk,
      MSubst.liftC_val, MSubst.liftC_all, Tm.subst_lift_z, Tm.subst_lift_lift_sz, csubst])

/-- The laws are closed under substitution, when the axioms are. -/
theorem CLaw.substClosed (hAx : CAx.SubstClosed Ax) : CLaw.SubstClosed 𝓔 Ax :=
  CLaw.proof_substClosed hAx

end Ref

end SSA.Vff77e904
