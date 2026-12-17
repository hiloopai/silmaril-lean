module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaSubst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaSubst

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

theorem CJudg.SubstOK.apply {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔}
    (h : CJudg.SubstOK 𝒪 Ax R j) {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) :
    CDerOn 𝒪 𝓔 Ax R (j.subst σ) :=
  CJudg.SubstOK.proof_apply h σ

variable {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

theorem CDerOn.substOK {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R j) : CJudg.SubstOK 𝒪 Ax R j :=
  CDerOn.proof_substOK hq hq' hlaw h

theorem CDerOn.subst {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDerOn 𝒪 𝓔 Ax R (j.subst σ) :=
  CDerOn.proof_subst hq hq' hlaw h σ

theorem CDerOn.subst_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ∀ b, ¬ R b .eqEffectReg)
    (hE' : ∀ b, ¬ R b .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) (hj : j.IsTy)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDerOn 𝒪 𝓔 Ax R (j.subst σ) :=
  ((h.typing hE hE' hj).subst ⟨hq, rfl⟩ (fun _ h => absurd h.2 (by decide))
    (fun _ h => absurd h.2 (by decide)) σ).mono fun _ _ h => h.1

theorem CDer.subst (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) {j : CJudg T 𝓔} (h : CDer 𝒪 𝓔 Ax j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDer 𝒪 𝓔 Ax (j.subst σ) :=
  CDer.proof_subst hlaw h σ

end Ref

end SSA.Va743ddf4
