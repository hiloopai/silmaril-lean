module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaBetaLab.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaBetaLab

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBetaLab.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

section Inv

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}

theorem GenLabD16.fst_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M) : FstInvD16 Sg 𝓔 Ax R μ L t M :=
  GenLabD16.proof_fst_inv_aux hS h

theorem GenLabD16.snd_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M) : SndInvD16 Sg 𝓔 Ax R μ L t M :=
  GenLabD16.proof_snd_inv_aux hS h

theorem GenLabD16.pair_inv_aux (hS : ∀ c, c.isGen = true → R false c)
    (h : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M) : PairInvD16 Sg 𝓔 Ax R μ L t M :=
  GenLabD16.proof_pair_inv_aux hS h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S6), `π₁`**: the rule can be inverted. -/
theorem CDerOnD16.fst_inv {k' : S.LTy} {u : CTmD16 T Γ l (.lab (.prod k k'))}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L (.fst u) M)) :
    ∃ M₂ : LTyRD16 T.parts Γ k', CDerOnD16 Sg 𝓔 Ax R (.lab μ L u (.prod M M₂)) :=
  GenLabD16.fst_inv_aux hS (h.gen_lab hS hI hE hE')

/-- **(S6), `π₂`**: the rule can be inverted. -/
theorem CDerOnD16.snd_inv {k' : S.LTy} {u : CTmD16 T Γ l (.lab (.prod k' k))}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L (.snd u) M)) :
    ∃ M₁ : LTyRD16 T.parts Γ k', CDerOnD16 Sg 𝓔 Ax R (.lab μ L u (.prod M₁ M)) :=
  GenLabD16.snd_inv_aux hS (h.gen_lab hS hI hE hE')

/-- **(S6), the pair**: the rule can be inverted. -/
theorem CDerOnD16.pair_inv {k' : S.LTy} {s : CTmD16 T Γ l (.lab k')} {M₂ : LTyRD16 T.parts Γ k'}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L (.pair t s) (.prod M M₂))) :
    CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M) ∧ CDerOnD16 Sg 𝓔 Ax R (.lab μ L s M₂) :=
  GenLabD16.pair_inv_aux hS (h.gen_lab hS hI hE hE')

/-- **(S7), ∧-β, first**: `Γ | k : L ⊢ π₁ ⟨t, s⟩ : M` gives `Γ | k : L ⊢ t : M`. -/
theorem CDerOnD16.and_beta1 {k' : S.LTy} {s : CTmD16 T Γ l (.lab k')}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L (.fst (.pair t s)) M)) : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M) := by
  obtain ⟨M₂, h'⟩ := h.fst_inv hS hI hE hE'
  exact (h'.pair_inv hS hI hE hE').1

/-- **(S7), ∧-β, second**: `Γ | k : L ⊢ π₂ ⟨t, s⟩ : M` gives `Γ | k : L ⊢ s : M`. -/
theorem CDerOnD16.and_beta2 {k' : S.LTy} {t' : CTmD16 T Γ l (.lab k')} {s : CTmD16 T Γ l (.lab k)}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L (.snd (.pair t' s)) M)) : CDerOnD16 Sg 𝓔 Ax R (.lab μ L s M) := by
  obtain ⟨M₁, h'⟩ := h.snd_inv hS hI hE hE'
  exact (h'.pair_inv hS hI hE hE').2

/-- The rule ∧-β, first, with the typing of the left side only. -/
theorem CDerOnD16.andBeta1_left {b : Bool} (hc : R b .andBeta1) {k' : S.LTy}
    {s : CTmD16 T Γ l (.lab k')} (h : CDerOnD16 Sg 𝓔 Ax R (.lab .part L (.fst (.pair t s)) M)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqLab b L (.fst (.pair t s)) t M) :=
  .andBeta1 hc h (h.and_beta1 hS hI hE hE')

/-- The rule ∧-β, second, with the typing of the left side only. -/
theorem CDerOnD16.andBeta2_left {b : Bool} (hc : R b .andBeta2) {k' : S.LTy}
    {t' : CTmD16 T Γ l (.lab k')} {s : CTmD16 T Γ l (.lab k)}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab .part L (.snd (.pair t' s)) M)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqLab b L (.snd (.pair t' s)) s M) :=
  .andBeta2 hc h (h.and_beta2 hS hI hE hE')

end Inv

/-- `r[v/x]`, weakened. -/
theorem CTmD16.subst₁_wk {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} (r : CTmD16 T (A :: Γ) l .reg)
    (v : Tm S .pure Γ A) :
    (r.ren (Ren.wk (A := B)).lift).subst₁ (v.ren Ren.wk) = (r.subst₁ v).wk :=
  CTmD16.proof_subst₁_wk r v

section Arr

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}

theorem GenLabD16.lam_beta_aux (hS : ∀ c, c.isGen = true → R false c) (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab)
    (h : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M) : LamBetaD16 Sg 𝓔 Ax R μ L t M :=
  GenLabD16.proof_lam_beta_aux hS hE hE' h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), ⇒-β**, where every effect is below a weakened one: `Γ | k : L ⊢ (λx. r) v : P ! ε` gives
`Γ | k : L ⊢ r[v/x] : P ! ε'` for an effect `ε'` with every predicate of `ε`.  The effect of the
jump is any effect with predicates among those of the label, so it is not the effect of `r[v/x]`;
and the effect of `r` under an `∃y` of the derivation is over `Γ, y`, which is where the hypothesis
is used. -/
theorem CDerOnD16.arr_beta {A : S.Ty} {r : CTmD16 T (A :: Γ) l .reg} {v : Tm S .pure Γ A}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ ε' : 𝓔.E Γ, CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  CDerOnD16.proof_arr_beta hS hI hE hE' h

/-- The rule ⇒-β with the typing of the left side only, where every effect is below a weakened
one. -/
theorem CDerOnD16.arrBeta_left {b : Bool} (hc : R b .arrBeta) {A : S.Ty}
    {r : CTmD16 T (A :: Γ) l .reg} {v : Tm S .pure Γ A} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part L (.app (.lam r) v) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L (.app (.lam r) v) (r.subst₁ v) P) := by
  obtain ⟨ε', h', -⟩ := h.arr_beta hS hI hE hE'
  exact .arrBeta hc h h'

end Arr

section Stoup

variable {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}

section On

variable {R' : Bool → CRuleD16 → Prop} (H : StoupRules Sg 𝓔 Ax R') (hsub : ∀ b c, R b c → R' b c)

include H hsub

theorem GenLabD16.slet_beta_aux (hI : ¬ R false .roInv)
    (h : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M) : SletBetaD16 Sg 𝓔 Ax R' μ L t M :=
  GenLabD16.proof_slet_beta_aux H hsub hI h

theorem GenLabD16.fix_beta_aux (hp : R' false .pair) (hI : ¬ R false .roInv)
    (h : GenLabD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t M) : FixBetaD16 Sg 𝓔 Ax R' L t M :=
  GenLabD16.proof_fix_beta_aux H hsub hp hI h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), stoup-β for a label term, with its conclusion in a set of rules**:
`Γ | k : L ⊢ let k' = t; s : K` with the rules `R` gives `Γ | k : L ⊢ s[t/k'] : K` with the rules
`R'`, which have those of `R` and are rules for (S4): by (S4) at each leaf of the block. -/
theorem CDerOnD16.slet_beta_lab_on {m : S.LTy} {t₀ : CTmD16 T Γ l (.lab m)} {s : CTmD16 T Γ m (.lab k)}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L (.slet t₀ s) M)) :
    CDerOnD16 Sg 𝓔 Ax R' (.lab μ L (s.ssubst t₀) M) :=
  GenLabD16.slet_beta_aux H hsub hI (h.gen_lab hS hI hE hE')

/-- **(S7), fix-β, in the partial mode, with its conclusion in a set of rules** that has the rule
of a pair: `Γ | k : L ⊢ fix s (k'. t) : M`, in either mode, gives
`Γ | k : L ⊢ t[⟨s, fix s (k'. t)⟩/k'] : M` in the partial mode.  Where the loop is typed by the
rule of the total mode at `∃n. M₀`, the unfolding is typed at `M₀` at `n` with the loop at
`∃m ≺ n. M₀`, which the loop has in the partial mode. -/
theorem CDerOnD16.fix_beta_on (hp : R' false .pair) {k₀ : S.LTy} {s : CTmD16 T Γ l (.lab k₀)}
    {t₀ : CTmD16 T Γ (.prod k₀ k) (.lab k)} (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L (.fix s t₀) M)) :
    CDerOnD16 Sg 𝓔 Ax R' (.lab .part L (t₀.ssubst (.pair s (.fix s t₀))) M) :=
  GenLabD16.fix_beta_aux H hsub hp hI (h.gen_lab hS hI hE hE')

end On

variable (hlaw : CLawD16.SubstClosed 𝓔 Ax) (hS : ∀ c, c.isGen = true → R false c)
  (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hlaw hS hI hE hE'

/-- **(S7), stoup-β for a label term**: `Γ | k : L ⊢ let k' = t; s : K` gives
`Γ | k : L ⊢ s[t/k'] : K`, with all the rules. -/
theorem CDerOnD16.slet_beta_lab {m : S.LTy} {t₀ : CTmD16 T Γ l (.lab m)} {s : CTmD16 T Γ m (.lab k)}
    (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L (.slet t₀ s) M)) : CDerD16 Sg 𝓔 Ax (.lab μ L (s.ssubst t₀) M) :=
  (h.slet_beta_lab_on (.all hlaw) (fun _ _ _ => trivial) hS hI hE hE').toCDer

/-- **(S7), fix-β, in the partial mode**: `Γ | k : L ⊢ fix s (k'. t) : M`, in either mode, gives
`Γ | k : L ⊢ t[⟨s, fix s (k'. t)⟩/k'] : M` in the partial mode, with all the rules. -/
theorem CDerOnD16.fix_beta {k₀ : S.LTy} {s : CTmD16 T Γ l (.lab k₀)}
    {t₀ : CTmD16 T Γ (.prod k₀ k) (.lab k)} (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L (.fix s t₀) M)) :
    CDerD16 Sg 𝓔 Ax (.lab .part L (t₀.ssubst (.pair s (.fix s t₀))) M) :=
  (h.fix_beta_on (.all hlaw) (fun _ _ _ => trivial) hS hI hE hE' trivial).toCDer

/-- The rule stoup-β for a label term, with the typing of the left side only. -/
theorem CDerOnD16.stoupBetaLab_left {b : Bool} {m : S.LTy} {t₀ : CTmD16 T Γ l (.lab m)}
    {s : CTmD16 T Γ m (.lab k)} (h : CDerOnD16 Sg 𝓔 Ax R (.lab .part L (.slet t₀ s) M)) :
    CDerD16 Sg 𝓔 Ax (.eqLab b L (.slet t₀ s) (s.ssubst t₀) M) :=
  .stoupBetaLab h.toCDer (h.slet_beta_lab hlaw hS hI hE hE')

/-- The rule stoup-β for a region, with the typing of the left side only. -/
theorem CDerOnD16.stoupBetaReg_left {b : Bool} {m : S.LTy} {t₀ : CTmD16 T Γ l (.lab m)}
    {r : CTmD16 T Γ m .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part L (.slet t₀ r) P ε)) :
    CDerD16 Sg 𝓔 Ax (.eqReg b L (.slet t₀ r) (r.ssubst t₀) P) :=
  .stoupBetaReg h.toCDer (h.slet_beta hlaw hS hI hE hE')

/-- The rule fix-β with the typing of the left side only. -/
theorem CDerOnD16.fixBeta_left {b : Bool} {k₀ : S.LTy} {s : CTmD16 T Γ l (.lab k₀)}
    {t₀ : CTmD16 T Γ (.prod k₀ k) (.lab k)} (h : CDerOnD16 Sg 𝓔 Ax R (.lab .part L (.fix s t₀) M)) :
    CDerD16 Sg 𝓔 Ax (.eqLab b L (.fix s t₀) (t₀.ssubst (.pair s (.fix s t₀))) M) :=
  .fixBeta h.toCDer (h.fix_beta hlaw hS hI hE hE')

end Stoup

end Ref

end SSA
