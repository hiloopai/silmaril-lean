module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSemRen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqSemRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSemRen.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

/-- A renaming denotes the same map of environments in the two models. -/
theorem ThrModel.renEnv_eq (T : ThrModel I.toInterpretation 𝒩) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    T.parts.renEnv ρ δ = I.renEnv ρ δ :=
  ThrModel.proof_renEnv_eq T ρ δ

/-- The names of a renamed environment are names of the environment. -/
theorem Model.supp_renEnv (ρ : Ren Γ Δ) (δ : I.env Δ) :
    supp (𝔸 := 𝔸) (I.renEnv ρ δ) ⊆ supp δ :=
  Model.proof_supp_renEnv ρ δ

/-- The postcondition of a renamed label type. -/
theorem postD_ren {l : S.LTy} (L : LTyR T.parts Γ l) (ρ : Ren Γ Δ) (δ : I.env Δ) (o : Obs) :
    postD (L.ren ρ) δ o = postD L (I.renEnv ρ δ) o :=
  proof_postD_ren L ρ δ o

/-- **The semantic equality of regions is kept by renaming.** -/
theorem _root_.SSA.Designated.SC.CEqReg.ren {E : EqSem T} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} (h : CEqReg E L r r' P) {ζ : Comp Δ} (ρ : MRen ξ ζ) :
    CEqReg E (L.ren ρ.all) (r.ren ρ) (r'.ren ρ) (P.ren ρ.all) :=
  _root_.SSA.Designated.SC.CEqReg.proof_ren h ρ

end Ref

end SSA.Designated
