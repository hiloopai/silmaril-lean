module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSemRen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSemRen.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

theorem ThrModel.proof_renEnv_eq (T : ThrModel I.toInterpretation 𝒩) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    T.parts.renEnv ρ δ = I.renEnv ρ δ := by
  rw [← Interpretation.substEnv_ofRen, ← Interpretation.substEnv_ofRen, T.substEnv_eq]

theorem Model.proof_supp_renEnv (ρ : Ren Γ Δ) (δ : I.env Δ) :
    supp (𝔸 := 𝔸) (I.renEnv ρ δ) ⊆ supp δ := by
  rw [← Interpretation.substEnv_ofRen]
  exact supp_substEnv _ δ

theorem proof_postD_ren {l : S.LTy} (L : LTyR T.parts Γ l) (ρ : Ren Γ Δ) (δ : I.env Δ) (o : Obs) :
    postD (L.ren ρ) δ o = postD L (I.renEnv ρ δ) o := by
  ext y
  show (∃ O', _ ∈ (L.map _ _).at δ y.1) ↔ ∃ O', _
  simp only [LTyR.at_map, T.proof_renEnv_eq]

theorem _root_.SSA.Designated.SC.CEqReg.proof_ren {E : EqSem T} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} (h : CEqReg E L r r' P) {ζ : Comp Δ} (ρ : MRen ξ ζ) :
    CEqReg E (L.ren ρ.all) (r.ren ρ) (r'.ren ρ) (P.ren ρ.all) := fun δ q hq D hD hqD => by
  have hq' : q ∈ P.sat (I.renEnv ρ.all δ) := by
    rw [← T.proof_renEnv_eq]
    exact hq
  have h1 := h (I.renEnv ρ.all δ) q hq' D ((Model.proof_supp_renEnv ρ.all δ).trans hD) hqD
  unfold SC.RelAt at h1 ⊢
  rw [CTm.den_ren, CTm.den_ren, proof_postD_ren]
  exact h1

end Ref

end SSA.Designated
