module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaSimAt.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaEtaVal.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaEtaVal

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaEtaVal.lean`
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

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {ε : 𝓔.E Γ}

theorem GenReg.newlock_precise_aux {t : CTm T Γ ξ l .reg}
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t P ε) :
    ∀ (R₀ : FmlIn T Γ) (r : CTm T (.base T.lck :: Γ) ξ.c l .reg), t = .newlock R₀ r →
      ∀ γ, (P.sat γ).Nonempty → Precise T.sem (R₀.at γ) :=
  GenReg.proof_newlock_precise_aux h

theorem CDerOn.newlock_precise (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab) {R₀ : FmlIn T Γ}
    {r : CTm T (.base T.lck :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.newlock R₀ r) P ε)) :
    ∀ γ, (P.sat γ).Nonempty → Precise T.sem (R₀.at γ) :=
  GenReg.newlock_precise_aux (h.gen_reg hS hI hE hE') R₀ r rfl

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)

include hS hI hE hE'

theorem CDerOn.prod_eta {A B : S.Ty} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r : CTm T (.prod A B :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  CDerOn.proof_prod_eta hS hI hE hE' h

omit hS hI hE hE' in
theorem CDerOn.prodEta_left (hS : ∀ c, c.isGen = true → R false c)
    (hI : ¬ R false .roInv) (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)
    {b : Bool} (hc : R b .prodEta) {A B : S.Ty} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r : CTm T (.prod A B :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L (.letpair v (r.subst MSubst.pair)) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (.letpair v (r.subst MSubst.pair)) (r.subst₁ v) P) :=
  .prodEta hc h (h.prod_eta hS hI hE hE')

omit hI in
theorem CDerOn.prod_eta_conv (hl : R false .letpair) {A B : S.Ty} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r : CTm T (.prod A B :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε) :=
  CDerOn.proof_prod_eta_conv hS hE hE' hl h

omit hI in
theorem CDerOn.sum_eta_conv (hk : R false .case) {A B : S.Ty} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r : CTm T (.sum A B :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn 𝒪 𝓔 Ax R
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) :=
  CDerOn.proof_sum_eta_conv hS hE hE' hk h

theorem CDerOn.sum_eta {A B : S.Ty} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r : CTm T (.sum A B :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  CDerOn.proof_sum_eta hS hI hE hE' h

omit hI in
theorem CDerOn.prodEta_right (hl : R false .letpair) {b : Bool} (hc : R b .prodEta) {A B : S.Ty}
    {v : Tm S .pure ξ.ctx (.prod A B)} {r : CTm T (.prod A B :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L (r.subst₁ v) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L (.letpair v (r.subst MSubst.pair)) (r.subst₁ v) P) :=
  .prodEta hc (h.prod_eta_conv hS hE hE' hl) h

theorem CDerOn.sumEta_left {b : Bool} (hc : R b .sumEta) {A B : S.Ty}
    {v : Tm S .pure ξ.ctx (.sum A B)} {r : CTm T (.sum A B :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v) P) :=
  .sumEta hc h (h.sum_eta hS hI hE hE')

omit hI in
theorem CDerOn.sumEta_right (hk : R false .case) {b : Bool} (hc : R b .sumEta) {A B : S.Ty}
    {v : Tm S .pure ξ.ctx (.sum A B)} {r : CTm T (.sum A B :: Γ) ξ.c l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg .part L (r.subst₁ v) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.eqReg b L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v) P) :=
  .sumEta hc (h.sum_eta_conv hS hE hE' hk) h

end Ref

end SSA.Va743ddf4
