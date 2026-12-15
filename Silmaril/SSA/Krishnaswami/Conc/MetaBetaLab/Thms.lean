module

public import Silmaril.SSA.Krishnaswami.Conc.MetaBetaLab.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaBetaLab

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaBetaLab.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

section Inv

variable {R : CRule → Prop} {Γ : Ctx S} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLab.fst_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : FstInv Sg 𝓔 Ax R μ L t M :=
  GenLab.proof_fst_inv_aux hS h

theorem GenLab.snd_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : SndInv Sg 𝓔 Ax R μ L t M :=
  GenLab.proof_snd_inv_aux hS h

theorem GenLab.pair_inv_aux (hS : ∀ c, c.isGen = true → R c)
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : PairInv Sg 𝓔 Ax R μ L t M :=
  GenLab.proof_pair_inv_aux hS h

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab)

include hS hI hE hE'

/-- **(S6), `π₁`**: the rule can be inverted. -/
theorem CDerOn.fst_inv {k' : S.LTy} {u : CTm T Γ l (.lab (.prod k k'))}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.fst u) M)) :
    ∃ M₂ : LTyR T.parts Γ k', CDerOn Sg 𝓔 Ax R (.lab μ L u (.prod M M₂)) :=
  GenLab.fst_inv_aux hS (h.gen_lab hS hI hE hE')

/-- **(S6), `π₂`**: the rule can be inverted. -/
theorem CDerOn.snd_inv {k' : S.LTy} {u : CTm T Γ l (.lab (.prod k' k))}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.snd u) M)) :
    ∃ M₁ : LTyR T.parts Γ k', CDerOn Sg 𝓔 Ax R (.lab μ L u (.prod M₁ M)) :=
  GenLab.snd_inv_aux hS (h.gen_lab hS hI hE hE')

/-- **(S6), the pair**: the rule can be inverted. -/
theorem CDerOn.pair_inv {k' : S.LTy} {s : CTm T Γ l (.lab k')} {M₂ : LTyR T.parts Γ k'}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.pair t s) (.prod M M₂))) :
    CDerOn Sg 𝓔 Ax R (.lab μ L t M) ∧ CDerOn Sg 𝓔 Ax R (.lab μ L s M₂) :=
  GenLab.pair_inv_aux hS (h.gen_lab hS hI hE hE')

/-- **(S7), ∧-β, first**: `Γ | k : L ⊢ π₁ ⟨t, s⟩ : M` gives `Γ | k : L ⊢ t : M`. -/
theorem CDerOn.and_beta1 {k' : S.LTy} {s : CTm T Γ l (.lab k')}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.fst (.pair t s)) M)) : CDerOn Sg 𝓔 Ax R (.lab μ L t M) := by
  obtain ⟨M₂, h'⟩ := h.fst_inv hS hI hE hE'
  exact (h'.pair_inv hS hI hE hE').1

/-- **(S7), ∧-β, second**: `Γ | k : L ⊢ π₂ ⟨t, s⟩ : M` gives `Γ | k : L ⊢ s : M`. -/
theorem CDerOn.and_beta2 {k' : S.LTy} {t' : CTm T Γ l (.lab k')} {s : CTm T Γ l (.lab k)}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.snd (.pair t' s)) M)) : CDerOn Sg 𝓔 Ax R (.lab μ L s M) := by
  obtain ⟨M₁, h'⟩ := h.snd_inv hS hI hE hE'
  exact (h'.pair_inv hS hI hE hE').2

/-- The rule ∧-β, first, with the typing of the left side only. -/
theorem CDerOn.andBeta1_left (hc : R .andBeta1) {b : Bool} {k' : S.LTy}
    {s : CTm T Γ l (.lab k')} (h : CDerOn Sg 𝓔 Ax R (.lab .part L (.fst (.pair t s)) M)) :
    CDerOn Sg 𝓔 Ax R (.eqLab b L (.fst (.pair t s)) t M) :=
  .andBeta1 hc h (h.and_beta1 hS hI hE hE')

/-- The rule ∧-β, second, with the typing of the left side only. -/
theorem CDerOn.andBeta2_left (hc : R .andBeta2) {b : Bool} {k' : S.LTy}
    {t' : CTm T Γ l (.lab k')} {s : CTm T Γ l (.lab k)}
    (h : CDerOn Sg 𝓔 Ax R (.lab .part L (.snd (.pair t' s)) M)) :
    CDerOn Sg 𝓔 Ax R (.eqLab b L (.snd (.pair t' s)) s M) :=
  .andBeta2 hc h (h.and_beta2 hS hI hE hE')

end Inv

/-- `r[v/x]`, weakened. -/
theorem CTm.subst₁_wk {Γ : Ctx S} {l : S.LTy} {A B : S.Ty} (r : CTm T (A :: Γ) l .reg)
    (v : Tm S .pure Γ A) :
    (r.ren (Ren.wk (A := B)).lift).subst₁ (v.ren Ren.wk) = (r.subst₁ v).wk :=
  CTm.proof_subst₁_wk r v

section Arr

variable {R : CRule → Prop} {Γ : Ctx S} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLab.lam_beta_aux (hS : ∀ c, c.isGen = true → R c) (hE : ¬ R .eqEffectReg)
    (hE' : ¬ R .eqEffectLab) (hB : 𝓔.WkBound)
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : LamBeta Sg 𝓔 Ax R μ L t M :=
  GenLab.proof_lam_beta_aux hS hE hE' hB h

variable (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
  (hE' : ¬ R .eqEffectLab) (hB : 𝓔.WkBound)

include hS hI hE hE' hB

/-- **(S7), ⇒-β**, where every effect is below a weakened one: `Γ | k : L ⊢ (λx. r) v : P ! ε` gives
`Γ | k : L ⊢ r[v/x] : P ! ε'` for an effect `ε'` with every predicate of `ε`.  The effect of the
jump is any effect with predicates among those of the label, so it is not the effect of `r[v/x]`;
and the effect of `r` under an `∃y` of the derivation is over `Γ, y`, which is where the hypothesis
is used. -/
theorem CDerOn.arr_beta {A : S.Ty} {r : CTm T (A :: Γ) l .reg} {v : Tm S .pure Γ A}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ ε' : 𝓔.E Γ, CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  CDerOn.proof_arr_beta hS hI hE hE' hB h

/-- The rule ⇒-β with the typing of the left side only, where every effect is below a weakened
one. -/
theorem CDerOn.arrBeta_left (hc : R .arrBeta) {b : Bool} {A : S.Ty}
    {r : CTm T (A :: Γ) l .reg} {v : Tm S .pure Γ A} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.app (.lam r) v) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.app (.lam r) v) (r.subst₁ v) P) := by
  obtain ⟨ε', h', -⟩ := h.arr_beta hS hI hE hE' hB
  exact .arrBeta hc h h'

end Arr

section Stoup

variable {R : CRule → Prop} {Γ : Ctx S} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}

theorem GenLab.slet_beta_aux (hlaw : CLaw.SubstClosed 𝓔 Ax) (hI : ¬ R .roInv)
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : SletBeta Sg 𝓔 Ax μ L t M :=
  GenLab.proof_slet_beta_aux hlaw hI h

theorem GenLab.fix_beta_aux (hlaw : CLaw.SubstClosed 𝓔 Ax)
    (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
    (hE' : ¬ R .eqEffectLab) (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) :
    FixBeta Sg 𝓔 Ax L t M :=
  GenLab.proof_fix_beta_aux hlaw hS hI hE hE' h

variable (hlaw : CLaw.SubstClosed 𝓔 Ax) (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
  (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)

include hlaw hS hI hE hE'

/-- **(S7), stoup-β for a label term**: `Γ | k : L ⊢ let k' = t; s : K` gives
`Γ | k : L ⊢ s[t/k'] : K`, by (S4) at each leaf of the block. -/
theorem CDerOn.slet_beta_lab {m : S.LTy} {t₀ : CTm T Γ l (.lab m)} {s : CTm T Γ m (.lab k)}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.slet t₀ s) M)) : CDer Sg 𝓔 Ax (.lab μ L (s.ssubst t₀) M) :=
  GenLab.slet_beta_aux hlaw hI (h.gen_lab hS hI hE hE')

/-- **(S7), fix-β, in the partial mode**: `Γ | k : L ⊢ fix s (k'. t) : M`, in either mode, gives
`Γ | k : L ⊢ t[⟨s, fix s (k'. t)⟩/k'] : M` in the partial mode.  Where the loop is typed by the
rule of the total mode at `∃n. M₀`, the unfolding is typed at `M₀` at `n` with the loop at
`∃m ≺ n. M₀`, which the loop has in the partial mode. -/
theorem CDerOn.fix_beta {k₀ : S.LTy} {s : CTm T Γ l (.lab k₀)}
    {t₀ : CTm T Γ (.prod k₀ k) (.lab k)} (h : CDerOn Sg 𝓔 Ax R (.lab μ L (.fix s t₀) M)) :
    CDer Sg 𝓔 Ax (.lab .part L (t₀.ssubst (.pair s (.fix s t₀))) M) :=
  GenLab.fix_beta_aux hlaw hS hI hE hE' (h.gen_lab hS hI hE hE')

/-- The rule stoup-β for a label term, with the typing of the left side only. -/
theorem CDerOn.stoupBetaLab_left {b : Bool} {m : S.LTy} {t₀ : CTm T Γ l (.lab m)}
    {s : CTm T Γ m (.lab k)} (h : CDerOn Sg 𝓔 Ax R (.lab .part L (.slet t₀ s) M)) :
    CDer Sg 𝓔 Ax (.eqLab b L (.slet t₀ s) (s.ssubst t₀) M) :=
  .stoupBetaLab h.toCDer (h.slet_beta_lab hlaw hS hI hE hE')

/-- The rule stoup-β for a region, with the typing of the left side only. -/
theorem CDerOn.stoupBetaReg_left {b : Bool} {m : S.LTy} {t₀ : CTm T Γ l (.lab m)}
    {r : CTm T Γ m .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.slet t₀ r) P ε)) :
    CDer Sg 𝓔 Ax (.eqReg b L (.slet t₀ r) (r.ssubst t₀) P) :=
  .stoupBetaReg h.toCDer (h.slet_beta hlaw hS hI hE hE')

/-- The rule fix-β with the typing of the left side only. -/
theorem CDerOn.fixBeta_left {b : Bool} {k₀ : S.LTy} {s : CTm T Γ l (.lab k₀)}
    {t₀ : CTm T Γ (.prod k₀ k) (.lab k)} (h : CDerOn Sg 𝓔 Ax R (.lab .part L (.fix s t₀) M)) :
    CDer Sg 𝓔 Ax (.eqLab b L (.fix s t₀) (t₀.ssubst (.pair s (.fix s t₀))) M) :=
  .fixBeta h.toCDer (h.fix_beta hlaw hS hI hE hE')

end Stoup

end Ref

end SSA
