module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRewrite.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaRewrite

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRewrite.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I}

variable {𝓔 : CEffAlgRev T}

variable {Sg : Specs I} {Ax : CAx T}

/-- The theorem, in the form of the induction. -/
theorem CDerOnRev.simOK (hC : 𝓔.ThreadCongr) {R : CRuleRev → Prop} (hs : R .subEffectReg)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {j : CJudgRev T 𝓔}
    (h : CDerOnRev Sg 𝓔 Ax R j) : j.SimOK Sg Ax R :=
  CDerOnRev.proof_simOK hC hs hE hE' h

/-- **A typing of a region is a typing of every region that is the same but for values equal in
every environment**, for rules that have `sub-effect` and no rule `eq-effect`. -/
theorem CDerOnRev.sim (hC : 𝓔.ThreadCongr) {R : CRuleRev → Prop} (hs : R .subEffectReg)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {Γ : Ctx S} {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L r P ε)) (hr : r.Sim r') :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L r' P ε) :=
  h.simOK hC hs hE hE' r' hr

/-- The same, for a label term. -/
theorem CDerOnRev.sim_lab (hC : 𝓔.ThreadCongr) {R : CRuleRev → Prop} (hs : R .subEffectReg)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {Γ : Ctx S} {μ : Mode} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t t' : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOnRev Sg 𝓔 Ax R (.lab μ L t M)) (ht : t.Sim t') : CDerOnRev Sg 𝓔 Ax R (.lab μ L t' M) :=
  h.simOK hC hs hE hE' t' ht

/-- **`rewrite` for typing, for two values equal in every environment**: `r[v/z] : P ! ε` gives
`r[w/z] : P ! ε`. -/
theorem CDerOnRev.rewrite_typing (hC : 𝓔.ThreadCongr) {R : CRuleRev → Prop} (hs : R .subEffectReg)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {Γ : Ctx S} {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {A : S.Ty} (r : CTm T (A :: Γ) l .reg) {v w : Tm S .pure Γ A}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (hv : ∀ γ, I.val v γ = I.val w γ)
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (r.subst₁ w) P ε) :=
  h.sim hC hs hE hE' (CTm.Sim.subst₁ r hv)

/-- `rewrite` for the typing of a label term, for two values equal in every environment. -/
theorem CDerOnRev.rewrite_typing_lab (hC : 𝓔.ThreadCongr) {R : CRuleRev → Prop}
    (hs : R .subEffectReg) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {Γ : Ctx S}
    {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} (t : CTm T (A :: Γ) l (.lab k))
    {v w : Tm S .pure Γ A} {M : LTyR T.parts Γ k} (hv : ∀ γ, I.val v γ = I.val w γ)
    (h : CDerOnRev Sg 𝓔 Ax R (.lab μ L (t.subst₁ v) M)) :
    CDerOnRev Sg 𝓔 Ax R (.lab μ L (t.subst₁ w) M) :=
  h.sim_lab hC hs hE hE' (CTm.Sim.subst₁ t hv)

end Ref

end SSA
