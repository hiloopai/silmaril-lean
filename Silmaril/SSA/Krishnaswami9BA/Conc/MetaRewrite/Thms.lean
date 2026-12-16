module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRewrite.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.MetaRewrite

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRewrite.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

variable {𝓔 : CEffAlg9BA T}

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- The theorem, in the form of the induction. -/
theorem CDerOn9BA.simOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudg9BA T 𝓔}
    (h : CDerOn9BA Sg 𝓔 Ax R j) : j.SimOK Sg Ax R :=
  CDerOn9BA.proof_simOK hs hE hE' h

/-- **A typing of a region is a typing of every region that is the same but for values equal in
every environment**, for rules that have `sub-effect` and no rule `eq-effect`. -/
theorem CDerOn9BA.sim {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode}
    {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε)) (hr : r.Sim r') :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L r' P ε) :=
  h.simOK hs hE hE' r' hr

/-- The same, for a label term. -/
theorem CDerOn9BA.sim_lab {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode}
    {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t t' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : CDerOn9BA Sg 𝓔 Ax R (.lab μ L t M)) (ht : t.Sim t') : CDerOn9BA Sg 𝓔 Ax R (.lab μ L t' M) :=
  h.simOK hs hE hE' t' ht

/-- **`rewrite` for typing, for two values equal in every environment**: `r[v/z] : P ! ε` gives
`r[w/z] : P ! ε`. -/
theorem CDerOn9BA.rewrite_typing {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode}
    {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {A : S.Ty} (r : CTm9BA T (A :: Γ) ξ.c l .reg) {v w : Tm S .pure ξ.ctx A}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (hv : ∀ γ, I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (r.subst₁ w) P ε) :=
  h.sim hs hE hE' (CTm9BA.Sim.subst₁ r hv)

/-- `rewrite` for the typing of a label term, for two values equal in every environment. -/
theorem CDerOn9BA.rewrite_typing_lab {R : Bool → CRuleD16 → Prop}
    (hs : R false .subEffectReg) (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    {Γ : Ctx S} {ξ : Comp Γ}
    {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} (t : CTm9BA T (A :: Γ) ξ.c l (.lab k))
    {v w : Tm S .pure ξ.ctx A} {M : LTyRD16 T.parts Γ k} (hv : ∀ γ, I.val v.lg γ = I.val w.lg γ)
    (h : CDerOn9BA Sg 𝓔 Ax R (.lab μ L (t.subst₁ v) M)) :
    CDerOn9BA Sg 𝓔 Ax R (.lab μ L (t.subst₁ w) M) :=
  h.sim_lab hs hE hE' (CTm9BA.Sim.subst₁ t hv)

end Ref

end SSA
