module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaStar.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaRen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaStar.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

theorem Graded.CDer.proof_toMode_reg {μ μ' : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : Graded.CDer Sg 𝓔 Ax (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    Graded.CDer Sg 𝓔 Ax (.reg μ' L r P ε) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetReg h

theorem Graded.CDer.proof_toMode_lab {μ μ' : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : Graded.CDer Sg 𝓔 Ax (.lab μ L t M))
    (hμ : Mode.Below μ' μ) : Graded.CDer Sg 𝓔 Ax (.lab μ' L t M) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetLab h

theorem Graded.CDerOn.proof_toMode_reg {R : Bool → CRuleD16 → Prop} (hf : R false .forgetReg) {μ μ' : Mode}
    {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ' L r P ε) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetReg hf h

theorem Graded.CDerOn.proof_toMode_lab {R : Bool → CRuleD16 → Prop} (hf : R false .forgetLab) {μ μ' : Mode}
    {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (hμ : Mode.Below μ' μ) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L t M) := by
  cases μ' with
  | tot => cases hμ rfl; exact h
  | part =>
    cases μ with
    | part => exact h
    | tot => exact .forgetLab hf h

end Ref

end SSA
