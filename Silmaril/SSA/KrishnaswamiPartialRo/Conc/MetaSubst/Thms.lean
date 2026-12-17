module

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaSubst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPartialRo.Conc.MetaSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSubst.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V60339516

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

variable {𝒪 : OpSpecs T} {Ax : CAx T}

/-- Value and ghost substitutions preserve derivability under the indicated rule closures. -/
theorem CDerOn.substOK {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R j) : CJudg.SubstOK 𝒪 Ax R j :=
  CDerOn.proof_substOK hq hq' hlaw h

theorem CDerOn.subst {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDerOn 𝒪 𝓔 Ax R (j.subst σ) :=
  (h.substOK hq hq' hlaw).apply σ

theorem CDerOn.subst_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) (hj : j.IsTy)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDerOn 𝒪 𝓔 Ax R (j.subst σ) :=
  ((h.typing hE hE' hj).subst ⟨hq, rfl⟩ (fun _ h => absurd h.2 (by decide))
    (fun _ h => absurd h.2 (by decide)) σ).mono fun _ _ h => h.1

theorem CDer.subst (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) {j : CJudg T 𝓔} (h : CDer 𝒪 𝓔 Ax j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDer 𝒪 𝓔 Ax (j.subst σ) :=
  (h.toOn.subst trivial (fun _ _ => trivial) (fun _ _ => hlaw) σ).toCDer

end Ref

end SSA.V60339516
