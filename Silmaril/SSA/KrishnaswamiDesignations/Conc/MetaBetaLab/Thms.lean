module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaBetaLab.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.MetaBetaLab

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaBetaLab.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

section Inv

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy}
  {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLab.fst_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : FstInv Sg 𝓔 Ax R μ L t M :=
  GenLab.proof_fst_inv_aux hS h

theorem GenLab.snd_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : SndInv Sg 𝓔 Ax R μ L t M :=
  GenLab.proof_snd_inv_aux hS h

theorem GenLab.pair_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : PairInv Sg 𝓔 Ax R μ L t M :=
  GenLab.proof_pair_inv_aux hS h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S6), `π₁`**: the rule can be inverted. -/
theorem CDerOn.fst_inv {k' : S.LTy} {u : CTm T Γ ξ l (.lab (.prod k k'))}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.fst u) M)) :
    ∃ M₂ : LTyR T.parts Γ k', CDerOn Sg 𝓔 Ax R (.lab μ L u (.prod M M₂)) :=
  GenLab.fst_inv_aux hS (h.gen_lab hS hI hE hE')

/-- **(S6), `π₂`**: the rule can be inverted. -/
theorem CDerOn.snd_inv {k' : S.LTy} {u : CTm T Γ ξ l (.lab (.prod k' k))}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.snd u) M)) :
    ∃ M₁ : LTyR T.parts Γ k', CDerOn Sg 𝓔 Ax R (.lab μ L u (.prod M₁ M)) :=
  GenLab.snd_inv_aux hS (h.gen_lab hS hI hE hE')

/-- **(S6), the pair**: the rule can be inverted. -/
theorem CDerOn.pair_inv {k' : S.LTy} {s : CTm T Γ ξ l (.lab k')} {M₂ : LTyR T.parts Γ k'}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.pair t s) (.prod M M₂))) :
    CDerOn Sg 𝓔 Ax R (.lab μ L t M) ∧ CDerOn Sg 𝓔 Ax R (.lab μ L s M₂) :=
  GenLab.pair_inv_aux hS (h.gen_lab hS hI hE hE')

/-- **(S7), ∧-β, first**: `Γ | k : L ⊢ π₁ ⟨t, s⟩ : M` gives `Γ | k : L ⊢ t : M`. -/
theorem CDerOn.and_beta1 {k' : S.LTy} {s : CTm T Γ ξ l (.lab k')}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.fst (.pair t s)) M)) : CDerOn Sg 𝓔 Ax R (.lab μ L t M) := by
  obtain ⟨M₂, h'⟩ := h.fst_inv hS hI hE hE'
  exact (h'.pair_inv hS hI hE hE').1

/-- **(S7), ∧-β, second**: `Γ | k : L ⊢ π₂ ⟨t, s⟩ : M` gives `Γ | k : L ⊢ s : M`. -/
theorem CDerOn.and_beta2 {k' : S.LTy} {t' : CTm T Γ ξ l (.lab k')} {s : CTm T Γ ξ l (.lab k)}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.snd (.pair t' s)) M)) : CDerOn Sg 𝓔 Ax R (.lab μ L s M) := by
  obtain ⟨M₁, h'⟩ := h.snd_inv hS hI hE hE'
  exact (h'.pair_inv hS hI hE hE').2

/-- The rule ∧-β, first, with the typing of the left side only. -/
theorem CDerOn.andBeta1_left {b : Bool} (hc : R b .andBeta1) {k' : S.LTy}
    {s : CTm T Γ ξ l (.lab k')} (h : CDerOn Sg 𝓔 Ax R (.lab .part L (.fst (.pair t s)) M)) :
    CDerOn Sg 𝓔 Ax R (.eqLab b L (.fst (.pair t s)) t M) :=
  .andBeta1 hc h (h.and_beta1 hS hI hE hE')

/-- The rule ∧-β, second, with the typing of the left side only. -/
theorem CDerOn.andBeta2_left {b : Bool} (hc : R b .andBeta2) {k' : S.LTy}
    {t' : CTm T Γ ξ l (.lab k')} {s : CTm T Γ ξ l (.lab k)}
    (h : CDerOn Sg 𝓔 Ax R (.lab .part L (.snd (.pair t' s)) M)) :
    CDerOn Sg 𝓔 Ax R (.eqLab b L (.snd (.pair t' s)) s M) :=
  .andBeta2 hc h (h.and_beta2 hS hI hE hE')

end Inv

/-- `r[v/x]`, weakened. -/
theorem CTm.subst₁_wk {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty}
    (r : CTm T (A :: Γ) ξ.c l .reg)
    (v : Tm S .pure ξ.ctx A) :
    (r.ren (MRen.wkC (A := B)).liftC).subst₁ (v.ren Ren.wk) = (r.subst₁ v).wk := by
  rw [CTm.wk_eq_subst (r.subst₁ v), CTm.subst_subst₁, MSubst.wkC_eq_ofRen, MSubst.liftC_ofRen,
    CTm.subst_ofRen, MSubst.ofRen_val, Tm.subst_ofRen]
  rfl

/-- `r[v/x]`, weakened by a ghost variable. -/
theorem CTm.subst₁_wkG {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {A B : S.Ty}
    (r : CTm T (A :: Γ) ξ.c l .reg) (v : Tm S .pure ξ.ctx A) :
    (r.ren (MRen.wkG (A := B)).liftC).subst₁ v = (r.subst₁ v).wkG :=
  CTm.proof_subst₁_wkG r v

section Arr

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy}
  {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLab.lam_beta_aux (hS : ∀ c, c.isGen = true → R false c) (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : LamBeta Sg 𝓔 Ax R μ L t M :=
  GenLab.proof_lam_beta_aux hS hE hE' h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), ⇒-β**, where every effect is below a weakened one: `Γ | k : L ⊢ (λx. r) v : P ! ε` gives
`Γ | k : L ⊢ r[v/x] : P ! ε'` for an effect `ε'` with every predicate of `ε`.  The effect of the
jump is any effect with predicates among those of the label, so it is not the effect of `r[v/x]`;
and the effect of `r` under an `∃y` of the derivation is over `Γ, y`, which is where the hypothesis
is used. -/
theorem CDerOn.arr_beta {A : S.Ty} {r : CTm T (A :: Γ) ξ.c l .reg} {v : Tm S .pure ξ.ctx A}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ ε' : 𝓔.E Γ, CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  CDerOn.proof_arr_beta hS hI hE hE' h

/-- The rule ⇒-β with the typing of the left side only, where every effect is below a weakened
one. -/
theorem CDerOn.arrBeta_left {b : Bool} (hc : R b .arrBeta) {A : S.Ty}
    {r : CTm T (A :: Γ) ξ.c l .reg} {v : Tm S .pure ξ.ctx A} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.app (.lam r) v) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.app (.lam r) v) (r.subst₁ v) P) := by
  obtain ⟨ε', h', -⟩ := h.arr_beta hS hI hE hE'
  exact .arrBeta hc h h'

end Arr

section Stoup

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy}
  {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}

section On

variable {R' : Bool → CRuleD16 → Prop} (H : StoupRules Sg 𝓔 Ax R') (hsub : ∀ b c, R b c → R' b c)

include H hsub

theorem GenLab.slet_beta_aux (hI : ¬ R false .roInv)
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : SletBeta Sg 𝓔 Ax R' μ L t M :=
  GenLab.proof_slet_beta_aux H hsub hI h

theorem GenLab.fix_beta_aux (hp : R' false .pair) (hI : ¬ R false .roInv)
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : FixBeta Sg 𝓔 Ax R' L t M :=
  GenLab.proof_fix_beta_aux H hsub hp hI h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), stoup-β for a label term, with its conclusion in a set of rules**:
`Γ | k : L ⊢ let k' = t; s : K` with the rules `R` gives `Γ | k : L ⊢ s[t/k'] : K` with the rules
`R'`, which have those of `R` and are rules for (S4): by (S4) at each leaf of the block. -/
theorem CDerOn.slet_beta_lab_on {m : S.LTy} {t₀ : CTm T Γ ξ l (.lab m)} {s : CTm T Γ ξ m (.lab k)}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.slet t₀ s) M)) :
    CDerOn Sg 𝓔 Ax R' (.lab μ L (s.ssubst t₀) M) :=
  GenLab.slet_beta_aux H hsub hI (h.gen_lab hS hI hE hE')

/-- **(S7), fix-β, in the partial mode, with its conclusion in a set of rules** that has the rule
of a pair: `Γ | k : L ⊢ fix s (k'. t) : M`, in either mode, gives
`Γ | k : L ⊢ t[⟨s, fix s (k'. t)⟩/k'] : M` in the partial mode.  Where the loop is typed by the
rule of the total mode at `∃n. M₀`, the unfolding is typed at `M₀` at `n` with the loop at
`∃m ≺ n. M₀`, which the loop has in the partial mode. -/
theorem CDerOn.fix_beta_on (hp : R' false .pair) {k₀ : S.LTy} {s : CTm T Γ ξ l (.lab k₀)}
    {t₀ : CTm T Γ ξ (.prod k₀ k) (.lab k)} (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.fix s t₀) M)) :
    CDerOn Sg 𝓔 Ax R' (.lab .part L (t₀.ssubst (.pair s (.fix s t₀))) M) :=
  GenLab.fix_beta_aux H hsub hp hI (h.gen_lab hS hI hE hE')

end On

variable (hlaw : CLaw.SubstClosed 𝓔 Ax) (hS : ∀ c, c.isGen = true → R false c)
  (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hlaw hS hI hE hE'

/-- **(S7), stoup-β for a label term**: `Γ | k : L ⊢ let k' = t; s : K` gives
`Γ | k : L ⊢ s[t/k'] : K`, with all the rules. -/
theorem CDerOn.slet_beta_lab {m : S.LTy} {t₀ : CTm T Γ ξ l (.lab m)} {s : CTm T Γ ξ m (.lab k)}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.slet t₀ s) M)) : CDer Sg 𝓔 Ax (.lab μ L (s.ssubst t₀) M) :=
  (h.slet_beta_lab_on (.all hlaw) (fun _ _ _ => trivial) hS hI hE hE').toCDer

/-- **(S7), fix-β, in the partial mode**: `Γ | k : L ⊢ fix s (k'. t) : M`, in either mode, gives
`Γ | k : L ⊢ t[⟨s, fix s (k'. t)⟩/k'] : M` in the partial mode, with all the rules. -/
theorem CDerOn.fix_beta {k₀ : S.LTy} {s : CTm T Γ ξ l (.lab k₀)}
    {t₀ : CTm T Γ ξ (.prod k₀ k) (.lab k)} (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.fix s t₀) M)) :
    CDer Sg 𝓔 Ax (.lab .part L (t₀.ssubst (.pair s (.fix s t₀))) M) :=
  (h.fix_beta_on (.all hlaw) (fun _ _ _ => trivial) hS hI hE hE' trivial).toCDer

/-- The rule stoup-β for a label term, with the typing of the left side only. -/
theorem CDerOn.stoupBetaLab_left {b : Bool} {m : S.LTy} {t₀ : CTm T Γ ξ l (.lab m)}
    {s : CTm T Γ ξ m (.lab k)} (h : CDerOn Sg 𝓔 Ax R (.lab .part L (.slet t₀ s) M)) :
    CDer Sg 𝓔 Ax (.eqLab b L (.slet t₀ s) (s.ssubst t₀) M) :=
  .stoupBetaLab h.toCDer (h.slet_beta_lab hlaw hS hI hE hE')

/-- The rule stoup-β for a region, with the typing of the left side only. -/
theorem CDerOn.stoupBetaReg_left {b : Bool} {m : S.LTy} {t₀ : CTm T Γ ξ l (.lab m)}
    {r : CTm T Γ ξ m .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.slet t₀ r) P ε)) :
    CDer Sg 𝓔 Ax (.eqReg b L (.slet t₀ r) (r.ssubst t₀) P) :=
  .stoupBetaReg h.toCDer (h.slet_beta hlaw hS hI hE hE')

/-- The rule fix-β with the typing of the left side only. -/
theorem CDerOn.fixBeta_left {b : Bool} {k₀ : S.LTy} {s : CTm T Γ ξ l (.lab k₀)}
    {t₀ : CTm T Γ ξ (.prod k₀ k) (.lab k)} (h : CDerOn Sg 𝓔 Ax R (.lab .part L (.fix s t₀) M)) :
    CDer Sg 𝓔 Ax (.eqLab b L (.fix s t₀) (t₀.ssubst (.pair s (.fix s t₀))) M) :=
  .fixBeta h.toCDer (h.fix_beta hlaw hS hI hE hE')

end Stoup

end Ref

end SSA.Designated
