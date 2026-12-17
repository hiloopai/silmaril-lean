module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaSubst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.MetaSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSubst.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

/-- What (S3) says of a judgement, in one form for the four. -/
theorem CJudg.SubstOK.apply {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔}
    (h : j.SubstOK 𝒪 Ax R) {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) :
    CDerOn 𝒪 𝓔 Ax R (j.subst σ) :=
  CJudg.SubstOK.proof_apply h σ

variable {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

/-- (S3), in the form of the induction. -/
theorem CDerOn.substOK {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → CLaw.SubstClosed 𝓔 Ax) {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R j) : j.SubstOK 𝒪 Ax R :=
  CDerOn.proof_substOK hq hq' hlaw h

theorem CDerOn.subst {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → CLaw.SubstClosed 𝓔 Ax) {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDerOn 𝒪 𝓔 Ax R (j.subst σ) :=
  (h.substOK hq hq' hlaw).apply σ

/-- **(S3), for typing without `eq-effect`**: for a set of rules that has `conseq` and no rule
`eq-effect`, a typing derivable with the rules is derivable with them after a substitution.  No
hypothesis on the laws: the derivation has no equation. -/
theorem CDerOn.subst_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) (hj : j.IsTy)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDerOn 𝒪 𝓔 Ax R (j.subst σ) :=
  ((h.typing hE hE' hj).subst ⟨hq, rfl⟩ (fun _ h => absurd h.2 (by decide))
    (fun _ h => absurd h.2 (by decide)) σ).mono fun _ _ h => h.1

end Ref

end SSA.Vff77e904
