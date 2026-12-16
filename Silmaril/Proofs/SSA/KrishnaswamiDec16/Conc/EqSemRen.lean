module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSemRen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSem.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Axiom.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSemRen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ Δ : Ctx S}

theorem ThrModelD16.proof_renEnv_eq (T : ThrModelD16 I) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    T.parts.renEnv ρ δ = I.renEnv ρ δ := by
  rw [← ModelD16.substEnv_ofRen, ← ModelD16.substEnv_ofRen, T.substEnv_eq]

theorem ModelD16.proof_supp_renEnv (ρ : Ren Γ Δ) (δ : I.env Δ) :
    supp (𝔸 := 𝔸) (I.renEnv ρ δ) ⊆ supp δ := by
  rw [← ModelD16.substEnv_ofRen]
  exact supp_substEnvD16 _ δ

theorem proof_postD_renD16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (ρ : Ren Γ Δ) (δ : I.env Δ) (o : Obs) :
    postDD16 (L.ren ρ) δ o = postDD16 L (I.renEnv ρ δ) o := by
  ext y
  show (∃ O', _ ∈ (L.map _ _).at δ y.1) ↔ ∃ O', _
  simp only [LTyRD16.at_map, T.proof_renEnv_eq]

theorem CEqRegD16.proof_ren {E : EqSemD16 T} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ} (h : CEqRegD16 E L r r' P) (ρ : Ren Γ Δ) :
    CEqRegD16 E (L.ren ρ) (r.ren ρ) (r'.ren ρ) (P.ren ρ) := fun δ q hq D hD hqD => by
  have hq' : q ∈ P.sat (I.renEnv ρ δ) := by
    rw [← T.proof_renEnv_eq]
    exact hq
  have h1 := h (I.renEnv ρ δ) q hq' D ((ModelD16.proof_supp_renEnv ρ δ).trans hD) hqD
  unfold RelAtD16 at h1 ⊢
  rw [CTmD16.den_ren, CTmD16.den_ren, proof_postD_renD16]
  exact h1

end Ref

end SSA
