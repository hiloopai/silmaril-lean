module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaBetaLab.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaLawLeft.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLift.Generic.MetaLawLeft

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLawLeft.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

section Laws

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.observe_beta_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: Γ) ξ.g l .reg) (e : Tm S .pure Γ A)
      (P' : CAssn T Γ), t = .observe A Q r → P'.Entails P →
      P'.Entails ((liftA T (Q.subst e)).star .top) →
      CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.gsubst₁ e) P' ε) :=
  Proofs.GenReg.observe_beta_aux hS hE hE' h

theorem GenReg.observe_discard_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T Γ ξ l .reg) (P' : CAssn T Γ),
      t = .observe A Q r.wkG → P'.Entails P → CDerOn 𝒪 𝓔 Ax R (.reg μ L r P' ε) :=
  Proofs.GenReg.observe_discard_aux hS hE hE' h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
include hS hI hE hE'

/-- **(S7), `observe-discard`**: `Γ | k : L ⊢ observe x. Q; r : P ! ε`, for `r` without `x`, gives
`Γ | k : L ⊢ r : P ! ε`. -/
theorem CDerOn.observe_discard {A : S.Ty} {Q : Assn I (A :: Γ)} {r : CTm T Γ ξ l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.observe A Q r.wkG) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) :=
  GenReg.observe_discard_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r P rfl fun _ _ hw => hw

/-- The law `observe-discard` with the typing of the left side only. -/
theorem CDerOn.observeDiscard_left {b : Bool} (hc : R b .law) {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T Γ ξ l .reg} (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L (.observe A Q r.wkG) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (.observe A Q r.wkG) r P) :=
  .law hc (Ty := fun _ => False) (.observeDiscard Q r) (fun _ h => h.elim) h
    ((CDerOn.observe_discard (h := h)) hS hI hE hE')

/-- **(S7), `observe`**: `Γ | k : L ⊢ observe x. Q; r : P ! ε` and `P ⊢ Q[e/x] ∗ ⊤` give
`Γ | k : L ⊢ r[e/x] : P ! ε`. -/
theorem CDerOn.observe_beta {A : S.Ty} {Q : Assn I (A :: Γ)} {r : CTm T (A :: Γ) ξ.g l .reg}
    (e : Tm S .pure Γ A) (hQ : P.Entails ((liftA T (Q.subst e)).star .top))
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.observe A Q r) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.gsubst₁ e) P ε) :=
  GenReg.observe_beta_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r e P rfl (fun _ _ hw => hw) hQ

/-- The law `observe` with the typing of the left side only. -/
theorem CDerOn.observeLaw_left {b : Bool} (hc : R b .law) {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hf : ∀ γ, (P.sat γ).Nonempty → (Q.fam γ).Functional)
    (hQ : P.Entails ((liftA T (Q.subst e)).star .top))
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L (.observe A Q r) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (.observe A Q r) (r.gsubst₁ e) P) :=
  .law hc (Ty := fun _ => False) (.observe e r hf hQ) (fun _ h => h.elim) h
    ((CDerOn.observe_beta (h := h)) hS hI hE hE' e hQ)

end Laws

end SSA.V2cf150ea.Ref

namespace SSA.V60339516.Ref.CDerOn
export SSA.V2cf150ea.Ref.CDerOn (observeDiscard_left observeLaw_left observe_beta observe_discard)
end SSA.V60339516.Ref.CDerOn
