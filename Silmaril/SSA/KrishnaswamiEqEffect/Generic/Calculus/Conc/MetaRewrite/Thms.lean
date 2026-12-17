module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaRewrite.Defs
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaRewrite

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaRewrite.lean`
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

variable {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

variable {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

theorem CDerOn.simOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab) {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R j) : CJudg.SimOK 𝒪 Ax R j :=
  CDerOn.proof_simOK hs hE hE' h

theorem CDerOn.sim {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab) {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode}
    {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) (hr : r.Sim r') :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L r' P ε) :=
  h.simOK hs hE hE' r' hr

theorem CDerOn.sim_lab {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab) {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode}
    {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) (ht : t.Sim t') : CDerOn 𝒪 𝓔 Ax R (.lab μ L t' M) :=
  h.simOK hs hE hE' t' ht

theorem CDerOn.rewrite_typing {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab) {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode}
    {l : S.LTy}
    {L : LTyR T.parts Γ l} {A : S.Ty} (r : CTm T (A :: Γ) ξ.c l .reg) {v w : Tm S .pure ξ.ctx A}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (hv : ∀ γ, I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.subst₁ w) P ε) :=
  h.sim hs hE hE' (CTm.Sim.subst₁ r hv)

theorem CDerOn.rewrite_typing_lab {R : Bool → CRuleD16 → Prop}
    (hs : R false .subEffectReg) (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)
    {Γ : Ctx S} {ξ : Comp Γ}
    {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} (t : CTm T (A :: Γ) ξ.c l (.lab k))
    {v w : Tm S .pure ξ.ctx A} {M : LTyR T.parts Γ k} (hv : ∀ γ, I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (t.subst₁ v) M)) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ L (t.subst₁ w) M) :=
  h.sim_lab hs hE hE' (CTm.Sim.subst₁ t hv)

end Ref

end SSA.Va743ddf4
