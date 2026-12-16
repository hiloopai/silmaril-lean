module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaStar.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRen.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Assn.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.MetaStar

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStar.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- forget-↓, to a mode below. -/
theorem CDer9BA.toMode_reg {μ μ' : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : CDer9BA Sg 𝓔 Ax (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDer9BA Sg 𝓔 Ax (.reg μ' L r P ε) :=
  CDer9BA.proof_toMode_reg h hμ

/-- forget-↓, to a mode below, for a label term. -/
theorem CDer9BA.toMode_lab {μ μ' : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CDer9BA Sg 𝓔 Ax (.lab μ L t M))
    (hμ : Mode.Below μ' μ) : CDer9BA Sg 𝓔 Ax (.lab μ' L t M) :=
  CDer9BA.proof_toMode_lab h hμ

/-- forget-↓, to a mode below, for the derivations with a set of rules. -/
theorem CDerOn9BA.toMode_reg {R : Bool → CRuleD16 → Prop} (hf : R false .forgetReg) {μ μ' : Mode}
    {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ' L r P ε) :=
  CDerOn9BA.proof_toMode_reg hf h hμ

/-- forget-↓, to a mode below, for a label term. -/
theorem CDerOn9BA.toMode_lab {R : Bool → CRuleD16 → Prop} (hf : R false .forgetLab) {μ μ' : Mode}
    {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : CDerOn9BA Sg 𝓔 Ax R (.lab μ L t M)) (hμ : Mode.Below μ' μ) :
    CDerOn9BA Sg 𝓔 Ax R (.lab μ' L t M) :=
  CDerOn9BA.proof_toMode_lab hf h hμ

end Ref

end SSA
