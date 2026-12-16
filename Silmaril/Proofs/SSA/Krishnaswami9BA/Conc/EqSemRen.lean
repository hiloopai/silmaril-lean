module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSemRen.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSem.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRen.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaTerm.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSemRen.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

theorem CEqReg9BA.proof_ren {E : EqSemD16 T} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ} (h : CEqReg9BA E L r r' P) {ζ : Comp Δ} (ρ : MRen ξ ζ) :
    CEqReg9BA E (L.ren ρ.all) (r.ren ρ) (r'.ren ρ) (P.ren ρ.all) := fun δ q hq D hD hqD => by
  have hq' : q ∈ P.sat (I.renEnv ρ.all δ) := by
    rw [← T.renEnv_eq]
    exact hq
  have h1 := h (I.renEnv ρ.all δ) q hq' D ((ModelD16.supp_renEnv ρ.all δ).trans hD) hqD
  unfold RelAtD16 at h1 ⊢
  rw [CTm9BA.den_ren, CTm9BA.den_ren, postD_renD16]
  exact h1

end Ref

end SSA
