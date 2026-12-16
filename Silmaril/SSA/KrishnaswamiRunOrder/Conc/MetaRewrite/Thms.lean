module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaRewrite.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.MetaRewrite

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRewrite.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

variable {Sg : OpSpecs T} {Ax : CAx T}

/-- The theorem, in the form of the induction. -/
theorem CDerOn.simOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : CJudg.SimOK Sg Ax R j :=
  CDerOn.proof_simOK hs hE hE' h

/-- **A typing of a region is a typing of every region that is the same but for values equal in
every environment**, for rules that have `sub-effect` and no rule `eq-effect`. -/
theorem CDerOn.sim {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode}
    {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (hr : r.Sim r') :
    CDerOn Sg 𝓔 Ax R (.reg μ L r' P ε) :=
  h.simOK hs hE hE' r' hr

/-- The same, for a label term. -/
theorem CDerOn.sim_lab {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode}
    {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (ht : t.Sim t') : CDerOn Sg 𝓔 Ax R (.lab μ L t' M) :=
  h.simOK hs hE hE' t' ht

/-- **`rewrite` for typing, for two values equal in every environment**: `r[v/z] : P ! ε` gives
`r[w/z] : P ! ε`. -/
theorem CDerOn.rewrite_typing {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode}
    {l : S.LTy}
    {L : LTyR T.parts Γ l} {A : S.Ty} (r : CTm T (A :: Γ) ξ.c l .reg) {v w : Tm S .pure ξ.ctx A}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (hv : ∀ γ, I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ w) P ε) :=
  h.sim hs hE hE' (CTm.Sim.subst₁ r hv)

/-- `rewrite` for the typing of a label term, for two values equal in every environment. -/
theorem CDerOn.rewrite_typing_lab {R : Bool → CRuleD16 → Prop}
    (hs : R false .subEffectReg) (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    {Γ : Ctx S} {ξ : Comp Γ}
    {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} (t : CTm T (A :: Γ) ξ.c l (.lab k))
    {v w : Tm S .pure ξ.ctx A} {M : LTyR T.parts Γ k} (hv : ∀ γ, I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (t.subst₁ v) M)) :
    CDerOn Sg 𝓔 Ax R (.lab μ L (t.subst₁ w) M) :=
  h.sim_lab hs hE hE' (CTm.Sim.subst₁ t hv)

end Ref

end SSA.RunOrder
