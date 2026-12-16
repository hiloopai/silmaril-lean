module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqEff.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSem.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffValid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqEff.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ}

variable {E : EqSemD16 T} {Es : EffSemD16 I} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

theorem CEffReg9BA.proof_of_eq_at (hW1 : NomSepAlg.W1 𝔸 W) {δ : Fx}
    (hK : ∀ π, δ.has π → E.KeepsEffAt Es π) {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (he : CEqReg9BA E L r r' P) (h : CEffReg9BA Es L r' P δ) : CEffReg9BA Es L r P δ :=
  fun π hπ γ q hq D hD hqD =>
    EffAtD16.of_eq_at hW1 (hK π hπ) (supports_mono hD (CTm9BA.supports_den r γ))
      (supports_mono hD (CTm9BA.supports_den r' γ)) hqD (he γ q hq D hD hqD)
      (h π hπ γ q hq D hD hqD)

theorem CEffLab9BA.proof_of_eq (hW1 : NomSepAlg.W1 𝔸 W) (hK : E.KeepsEff Es) {t t' : CTm9BA T Γ ξ l (.lab k)}
    {M : LTyRD16 T.parts Γ k} (he : CEqLab9BA E L t t' M) (h : CEffLab9BA Es L t' M) :
    CEffLab9BA Es L t M := fun π γ e hπ q hq D hD hqD =>
  EffAtD16.of_eq hW1 hK (supports_mono hD ((CTm9BA.funSupports_den t γ).apply e))
    (supports_mono hD ((CTm9BA.funSupports_den t' γ).apply e)) hqD (he γ e q hq D hD hqD)
    (h π γ e hπ q hq D hD hqD)

end Ref

end SSA
