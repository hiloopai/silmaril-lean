module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaBetaLab.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaLawLeft.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaLawLeft

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaLawLeft.lean`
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
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

section Laws

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.observe_beta_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: Γ) ξ.g l .reg) (e : Tm S .pure Γ A)
      (P' : CAssn T Γ), t = .observe A Q r → P'.Entails P →
      P'.Entails ((liftA T (Q.subst e)).star .top) →
      CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.gsubst₁ e) P' ε) :=
  GenReg.proof_observe_beta_aux hS hE hE' h

theorem GenReg.observe_discard_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T Γ ξ l .reg) (P' : CAssn T Γ),
      t = .observe A Q r.wkG → P'.Entails P → CDerOn 𝒪 𝓔 Ax R (.reg μ L r P' ε) :=
  GenReg.proof_observe_discard_aux hS hE hE' h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)

include hS hI hE hE'

theorem CDerOn.observe_discard {A : S.Ty} {Q : Assn I (A :: Γ)} {r : CTm T Γ ξ l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.observe A Q r.wkG) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) :=
  GenReg.observe_discard_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r P rfl fun _ _ hw => hw

theorem CDerOn.observeDiscard_left {b : Bool} (hc : R b .law) {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T Γ ξ l .reg} (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L (.observe A Q r.wkG) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (.observe A Q r.wkG) r P) :=
  .law hc (Ty := fun _ => False) (.observeDiscard Q r) (fun _ h => h.elim) h
    (h.observe_discard hS hI hE hE')

theorem CDerOn.observe_beta {A : S.Ty} {Q : Assn I (A :: Γ)} {r : CTm T (A :: Γ) ξ.g l .reg}
    (e : Tm S .pure Γ A) (hQ : P.Entails ((liftA T (Q.subst e)).star .top))
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.observe A Q r) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.gsubst₁ e) P ε) :=
  GenReg.observe_beta_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r e P rfl (fun _ _ hw => hw) hQ

theorem CDerOn.observeLaw_left {b : Bool} (hc : R b .law) {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hf : ∀ γ, (P.sat γ).Nonempty → (Q.fam γ).Functional)
    (hQ : P.Entails ((liftA T (Q.subst e)).star .top))
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L (.observe A Q r) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (.observe A Q r) (r.gsubst₁ e) P) :=
  .law hc (Ty := fun _ => False) (.observe e r hf hQ) (fun _ h => h.elim) h
    (h.observe_beta hS hI hE hE' e hQ)

end Laws

end Ref

end SSA.Va743ddf4
