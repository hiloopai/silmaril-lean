module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRewrite.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaRewrite

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRewrite.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-! ## The assertions of the rules depend on a value only through its meaning -/

section Congr

variable {Γ : Ctx S}

theorem AssnD16.eqTop_congr {A : S.Ty} {v v' : Tm S .pure Γ A} (h : ∀ γ, I.val v γ = I.val v' γ) :
    AssnD16.eqTop (I := I) v = AssnD16.eqTop v' :=
  AssnD16.proof_eqTop_congr h

theorem AssnD16.pairTop_congr {A B : S.Ty} {v v' : Tm S .pure Γ (.prod A B)}
    (h : ∀ γ, I.val v γ = I.val v' γ) : AssnD16.pairTop (I := I) v = AssnD16.pairTop v' :=
  AssnD16.proof_pairTop_congr h

theorem AssnD16.inlTop_congr {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
    (h : ∀ γ, I.val v γ = I.val v' γ) : AssnD16.inlTop (I := I) v = AssnD16.inlTop v' :=
  AssnD16.proof_inlTop_congr h

theorem AssnD16.inrTop_congr {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
    (h : ∀ γ, I.val v γ = I.val v' γ) : AssnD16.inrTop (I := I) v = AssnD16.inrTop v' :=
  AssnD16.proof_inrTop_congr h

theorem AssnD16.subst_congr {A : S.Ty} (P : AssnD16 I (A :: Γ)) {v v' : Tm S .pure Γ A}
    (h : ∀ γ, I.val v γ = I.val v' γ) : P.subst v = P.subst v' :=
  AssnD16.proof_subst_congr P h

theorem SpecD16.preAt_congr {f : S.EOp} (sp : SpecD16 I f) {v v' : Tm S .pure Γ (S.esrc f)}
    (e : Tm S .pure Γ sp.G) (h : ∀ γ, I.val v γ = I.val v' γ) : sp.preAt v e = sp.preAt v' e :=
  SpecD16.proof_preAt_congr sp e h

theorem SpecD16.postAt_congr {f : S.EOp} (sp : SpecD16 I f) {v v' : Tm S .pure Γ (S.esrc f)}
    (e : Tm S .pure Γ sp.G) (h : ∀ γ, I.val v γ = I.val v' γ) :
    sp.postAt v e = sp.postAt v' e :=
  SpecD16.proof_postAt_congr sp e h

variable {T : ThrModelD16 I}

/-- Two values equal in every environment are so in the model of parts. -/
theorem ThrModelD16.val_congr (T : ThrModelD16 I) {A : S.Ty} {v v' : Tm S .pure Γ A}
    (h : ∀ γ, I.val v γ = I.val v' γ) : ∀ γ, T.parts.val v γ = T.parts.val v' γ :=
  ThrModelD16.proof_val_congr T h

theorem handle_congrD16 {v v' : Tm S .pure Γ (.base T.tid)} (Q : FmlInD16 T Γ)
    (h : ∀ γ, I.val v γ = I.val v' γ) : handleD16 v Q = handleD16 v' Q :=
  proof_handle_congrD16 Q h

theorem cellA_congrD16 (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    {v v' : Tm S .pure Γ (.base T.lck)} (R : FmlInD16 T Γ) (h : ∀ γ, I.val v γ = I.val v' γ) :
    cellAD16 q hq hq' s v R = cellAD16 q hq hq' s v' R :=
  proof_cellA_congrD16 q hq hq' s R h

theorem lockA_congrD16 (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) {v v' : Tm S .pure Γ (.base T.lck)}
    (R : FmlInD16 T Γ) (h : ∀ γ, I.val v γ = I.val v' γ) :
    lockAD16 q hq hq' v R = lockAD16 q hq hq' v' R :=
  proof_lockA_congrD16 q hq hq' R h

theorem heldA_congrD16 (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) {v v' : Tm S .pure Γ (.base T.lck)}
    (R : FmlInD16 T Γ) (h : ∀ γ, I.val v γ = I.val v' γ) :
    heldAD16 q hq hq' v R = heldAD16 q hq hq' v' R :=
  proof_heldA_congrD16 q hq hq' R h

end Congr

variable {T : ThrModelD16 I}

variable {𝓔 : CEffAlgD16 T}

variable {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- The theorem, in the form of the induction. -/
theorem CDerOnD16.simOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) : j.SimOK Sg Ax R :=
  CDerOnD16.proof_simOK hs hE hE' h

/-- **A typing of a region is a typing of every region that is the same but for values equal in
every environment**, for rules that have `sub-effect` and no rule `eq-effect`. -/
theorem CDerOnD16.sim {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {Γ : Ctx S} {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε)) (hr : r.Sim r') :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L r' P ε) :=
  h.simOK hs hE hE' r' hr

/-- The same, for a label term. -/
theorem CDerOnD16.sim_lab {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {Γ : Ctx S} {μ : Mode}
    {l k : S.LTy}
    {L : LTyRD16 T.parts Γ l} {t t' : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M)) (ht : t.Sim t') : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t' M) :=
  h.simOK hs hE hE' t' ht

/-- **`rewrite` for typing, for two values equal in every environment**: `r[v/z] : P ! ε` gives
`r[w/z] : P ! ε`. -/
theorem CDerOnD16.rewrite_typing {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {Γ : Ctx S} {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {A : S.Ty} (r : CTmD16 T (A :: Γ) l .reg) {v w : Tm S .pure Γ A}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (hv : ∀ γ, I.val v γ = I.val w γ)
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ w) P ε) :=
  h.sim hs hE hE' (CTmD16.Sim.subst₁ r hv)

/-- `rewrite` for the typing of a label term, for two values equal in every environment. -/
theorem CDerOnD16.rewrite_typing_lab {R : Bool → CRuleD16 → Prop}
    (hs : R false .subEffectReg) (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    {Γ : Ctx S}
    {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} (t : CTmD16 T (A :: Γ) l (.lab k))
    {v w : Tm S .pure Γ A} {M : LTyRD16 T.parts Γ k} (hv : ∀ γ, I.val v γ = I.val w γ)
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L (t.subst₁ v) M)) :
    CDerOnD16 Sg 𝓔 Ax R (.lab μ L (t.subst₁ w) M) :=
  h.sim_lab hs hE hE' (CTmD16.Sim.subst₁ t hv)

end Ref

end SSA
