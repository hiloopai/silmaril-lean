module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaSubst.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaSubst.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

def CJudg.SubstOK (𝒪 : Specified.Ref.OpSpecs T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop
  | .reg (ξ := ξ) μ L r P ε => ∀ (Δ : Ctx S) (ζ : Comp Δ) (σ : MSubst ξ ζ),
      CDerOn 𝒪 𝓔 Ax R
        (.reg μ (L.substS σ.all) (r.subst σ) (P.substS σ.all) (𝓔.subst σ.all ε))
  | .lab (ξ := ξ) μ L t M => ∀ (Δ : Ctx S) (ζ : Comp Δ) (σ : MSubst ξ ζ),
      CDerOn 𝒪 𝓔 Ax R (.lab μ (L.substS σ.all) (t.subst σ) (M.substS σ.all))
  | .eqReg (ξ := ξ) b L r r' P => ∀ (Δ : Ctx S) (ζ : Comp Δ) (σ : MSubst ξ ζ),
      CDerOn 𝒪 𝓔 Ax R
        (.eqReg b (L.substS σ.all) (r.subst σ) (r'.subst σ) (P.substS σ.all))
  | .eqLab (ξ := ξ) b L t t' M => ∀ (Δ : Ctx S) (ζ : Comp Δ) (σ : MSubst ξ ζ),
      CDerOn 𝒪 𝓔 Ax R
        (.eqLab b (L.substS σ.all) (t.subst σ) (t'.subst σ) (M.substS σ.all))

end Ref

end SSA.Va743ddf4
