module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRewrite.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.MetaRewrite

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRewrite.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

/-! ## The assertions of the rules depend on a value only through its meaning -/

section Congr

variable {Γ : Ctx S} {ξ : Comp Γ}

theorem Assn.eqTop_congr {A : S.Ty} {v v' : Tm S .pure Γ A} (h : ∀ γ, I.val v γ = I.val v' γ) :
    Assn.eqTop (I := I) v = Assn.eqTop v' :=
  Assn.proof_eqTop_congr h

theorem Assn.pairTop_congr {A B : S.Ty} {v v' : Tm S .pure Γ (.prod A B)}
    (h : ∀ γ, I.val v γ = I.val v' γ) : Assn.pairTop (I := I) v = Assn.pairTop v' :=
  Assn.proof_pairTop_congr h

theorem Assn.inlTop_congr {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
    (h : ∀ γ, I.val v γ = I.val v' γ) : Assn.inlTop (I := I) v = Assn.inlTop v' :=
  Assn.proof_inlTop_congr h

theorem Assn.inrTop_congr {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
    (h : ∀ γ, I.val v γ = I.val v' γ) : Assn.inrTop (I := I) v = Assn.inrTop v' :=
  Assn.proof_inrTop_congr h

theorem Assn.subst_congr {A : S.Ty} (P : Assn I (A :: Γ)) {v v' : Tm S .pure Γ A}
    (h : ∀ γ, I.val v γ = I.val v' γ) : P.subst v = P.subst v' :=
  Assn.proof_subst_congr P h

theorem Spec.preAt_congr {f : S.EOp} (sp : Spec I f) {v v' : Tm S .pure Γ (S.esrc f)}
    (e : Tm S .pure Γ sp.G) (h : ∀ γ, I.val v γ = I.val v' γ) : sp.preAt v e = sp.preAt v' e :=
  Spec.proof_preAt_congr sp e h

theorem Spec.postAt_congr {f : S.EOp} (sp : Spec I f) {v v' : Tm S .pure Γ (S.esrc f)}
    (e : Tm S .pure Γ sp.G) (h : ∀ γ, I.val v γ = I.val v' γ) :
    sp.postAt v e = sp.postAt v' e :=
  Spec.proof_postAt_congr sp e h

variable {T : ThrModel I 𝒩}

/-- Two values equal in every environment are so in the model of parts. -/
theorem ThrModel.val_congr (T : ThrModel I 𝒩) {A : S.Ty} {v v' : Tm S .pure Γ A}
    (h : ∀ γ, I.val v γ = I.val v' γ) : ∀ γ, T.parts.val v γ = T.parts.val v' γ :=
  ThrModel.proof_val_congr T h

theorem handle_congr {v v' : Tm S .pure Γ (.base T.tid)} (Q : FmlIn T Γ)
    (h : ∀ γ, I.val v γ = I.val v' γ) : handle v Q = handle v' Q :=
  proof_handle_congr Q h

theorem cellA_congr (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    {v v' : Tm S .pure Γ (.base T.lck)} (R : FmlIn T Γ) (h : ∀ γ, I.val v γ = I.val v' γ) :
    cellA q hq hq' s v R = cellA q hq hq' s v' R :=
  proof_cellA_congr q hq hq' s R h

theorem lockA_congr (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) {v v' : Tm S .pure Γ (.base T.lck)}
    (R : FmlIn T Γ) (h : ∀ γ, I.val v γ = I.val v' γ) :
    lockA q hq hq' v R = lockA q hq hq' v' R :=
  proof_lockA_congr q hq hq' R h

theorem heldA_congr (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) {v v' : Tm S .pure Γ (.base T.lck)}
    (R : FmlIn T Γ) (h : ∀ γ, I.val v γ = I.val v' γ) :
    heldA q hq hq' v R = heldA q hq hq' v' R :=
  proof_heldA_congr q hq hq' R h

end Congr

variable {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

variable {Sg : Specs I} {Ax : CAx T}

/-- The theorem, in the form of the induction. -/
theorem CDerOn.simOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : j.SimOK Sg Ax R :=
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

end SSA.Designated
