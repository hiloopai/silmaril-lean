module

public import Silmaril.SSA.Krishnaswami.Conc.EqSem.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaRen.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaAssn.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Axiom.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSemRen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S}

theorem ThrModel.proof_renEnv_eq (T : ThrModel I) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    T.parts.renEnv ρ δ = I.renEnv ρ δ := by
  rw [← Model.substEnv_ofRen, ← Model.substEnv_ofRen, T.substEnv_eq]

theorem Model.proof_supp_renEnv (ρ : Ren Γ Δ) (δ : I.env Δ) :
    supp (𝔸 := 𝔸) (I.renEnv ρ δ) ⊆ supp δ := by
  rw [← Model.substEnv_ofRen]
  exact supp_substEnv _ δ

theorem proof_postD_ren {l : S.LTy} (L : LTyR T.parts Γ l) (ρ : Ren Γ Δ) (δ : I.env Δ) (o : Obs) :
    postD (L.ren ρ) δ o = postD L (I.renEnv ρ δ) o := by
  ext y
  show (∃ O', _ ∈ (L.map _ _).at δ y.1) ↔ ∃ O', _
  simp only [LTyR.at_map, T.proof_renEnv_eq]

theorem CEqReg.proof_ren {E : EqSem T} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ} (h : CEqReg E L r r' P) (ρ : Ren Γ Δ) :
    CEqReg E (L.ren ρ) (r.ren ρ) (r'.ren ρ) (P.ren ρ) := fun δ q hq D hD hqD => by
  have hq' : q ∈ P.sat (I.renEnv ρ δ) := by
    rw [← T.proof_renEnv_eq]
    exact hq
  have h1 := h (I.renEnv ρ δ) q hq' D ((Model.proof_supp_renEnv ρ δ).trans hD) hqD
  unfold RelAt at h1 ⊢
  rw [CTm.den_ren, CTm.den_ren, proof_postD_ren]
  exact h1

end Ref

end SSA
