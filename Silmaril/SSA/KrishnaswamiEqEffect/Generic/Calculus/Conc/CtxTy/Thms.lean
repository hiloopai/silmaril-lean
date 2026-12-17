module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.CtxTy.Defs
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.CtxTy

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/CtxTy.lean`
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
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩} {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}

variable {𝒪 : Specified.Ref.OpSpecs T} {𝓔 : CEffAlg T} {Ax : CAx T} {L' : LTyR T.parts Γ' l'}
  {P' : CAssn T Γ'}

theorem CCtxDer.cong_aux {R R₂ : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R₂ b c) {b : Bool}
    (hEq : ∀ c, c.isEq = true → R₂ b c) (hq : R₂ false .conseq)
    (hq' : ∀ b, R₂ b .congOpFresh → R₂ b .eqConseq) (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax)
    {J : CCtxJ T Γ' ξ' l'} (h : CCtxDer 𝒪 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm T Γ' ξ' l' .reg}, CDerOn 𝒪 𝓔 Ax R₂ (.eqReg b L' r r' P') →
      CDerOn 𝒪 𝓔 Ax R₂ (CEqJ.judg b (J.eq r r')) :=
  CCtxDer.proof_cong_aux hR hEq hq hq' hlaw h

theorem CCtxDer.cong {R R₂ : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R₂ b c) {b : Bool}
    (hEq : ∀ c, c.isEq = true → R₂ b c) (hq : R₂ false .conseq)
    (hq' : ∀ b, R₂ b .congOpFresh → R₂ b .eqConseq) (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax)
    {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn 𝒪 𝓔 Ax R₂ (.eqReg b L' r r' P')) {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer 𝒪 𝓔 Ax R L' P' J) : CDerOn 𝒪 𝓔 Ax R₂ (CEqJ.judg b (J.eq r r')) :=
  CCtxDer.cong_aux hR hEq hq hq' hlaw h he

theorem CCtxDer.cong_cDer (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) {R : Bool → CRuleD16 → Prop} {b : Bool}
    {r r' : CTm T Γ' ξ' l' .reg} (he : CEq 𝒪 𝓔 Ax b (.reg L' r r' P')) {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer 𝒪 𝓔 Ax R L' P' J) : CEq 𝒪 𝓔 Ax b (J.eq r r') :=
  (CCtxDer.cong (fun _ _ _ => trivial) (fun _ _ => trivial) trivial (fun _ _ => trivial) hlaw
    he.toOn h).toCDer

theorem CCtxDer.mono {R R₂ : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R₂ b c)
    {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer 𝒪 𝓔 Ax R L' P' J) : CCtxDer 𝒪 𝓔 Ax R₂ L' P' J :=
  CCtxDer.proof_mono hR h

end Ref

end SSA.Va743ddf4
