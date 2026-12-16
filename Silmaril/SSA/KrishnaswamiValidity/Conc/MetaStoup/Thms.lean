module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaStoup.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.MetaStoup

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaStoup.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}

/-- All the rules are rules for (S4), where the laws are closed under substitution. -/
theorem Graded.StoupRules.all (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax) :
    Graded.StoupRules Sg 𝓔 Ax (fun _ _ => True) :=
  Graded.StoupRules.proof_all hlaw

/-- **A set of rules without `eq-effect` is a set of rules for (S4)**, if it has the structural
rules of the block and the rules of the partial mode.  Weakening is (S2) and `frame` is (S5), for
typing without `eq-effect`: neither asks anything of the laws. -/
theorem Graded.StoupRules.of_noEqEffect {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    (hP : CRuleD16.HasPart R) (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) :
    Graded.StoupRules Sg 𝓔 Ax R :=
  Graded.StoupRules.proof_of_noEqEffect hS hP hE hE'

/-- (S2) for a label term whose type is beside a frame. -/
theorem Graded.StoupRules.wk_star {R : Bool → CRuleD16 → Prop} (H : Graded.StoupRules Sg 𝓔 Ax R) {μ : Mode}
    {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    {F : CAssnD16 T Γ} (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t (M.star F))) (A : S.Ty) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk (M.wk.star F.wk)) :=
  Graded.StoupRules.proof_wk_star H h A

/-- (S2), by a ghost variable, for a label term whose type is beside a frame. -/
theorem Graded.StoupRules.wkG_star {R : Bool → CRuleD16 → Prop} (H : Graded.StoupRules Sg 𝓔 Ax R) {μ : Mode}
    {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    {F : CAssnD16 T Γ} (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t (M.star F))) (A : S.Ty) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wkG (M.wk.star F.wk)) :=
  Graded.StoupRules.proof_wkG_star H h A

/-- (S4), in the form of the induction: the region or label term is derived with the rules `R₁`,
which have neither `then` nor `ro-inv`, and the conclusion is in the rules `R`, which have those
of `R₁` and are rules for (S4). -/
theorem Graded.CDerOn.stoupOK {R₁ R : Bool → CRuleD16 → Prop} (H : Graded.StoupRules Sg 𝓔 Ax R)
    (hsub : ∀ b c, R₁ b c → R b c)
    (hR : ∀ c, R₁ false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv) {j : Graded.CJudg T 𝓔}
    (h : Graded.CDerOn Sg 𝓔 Ax R₁ j) : j.StoupOK Sg Ax R :=
  Graded.CDerOn.proof_stoupOK H hsub hR h

section Statements

variable {R₁ R : Bool → CRuleD16 → Prop} {μ μ' : Mode} {l₀ l k : S.LTy}
  {L : LTyRD16 T.parts Γ l₀} {M : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l₀ (.lab l)}

section On

variable (H : Graded.StoupRules Sg 𝓔 Ax R) (hsub : ∀ b c, R₁ b c → R b c)
  (hR : ∀ c, R₁ false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv)

include H hsub hR

/-- (S4) with a frame, for a region, with its conclusion in the rules `R`: the label term has the
type of the stoup beside `F`. -/
theorem Graded.CDerOn.ssubstOn_frame_reg {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : Graded.CDerOn Sg 𝓔 Ax R₁ (.reg μ M r P ε)) (hμ : Mode.Below μ' μ) (F : CAssnD16 T Γ)
    (ht : Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L t (M.star F))) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ' L (r.ssubst t) (P.star F) ε) :=
  Graded.CDerOn.proof_ssubstOn_frame_reg H hsub hR hr hμ F ht

/-- (S4) with a frame, for a label term, with its conclusion in the rules `R`. -/
theorem Graded.CDerOn.ssubstOn_frame_lab {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : Graded.CDerOn Sg 𝓔 Ax R₁ (.lab μ M s K)) (hμ : Mode.Below μ' μ) (F : CAssnD16 T Γ)
    (ht : Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L t (M.star F))) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L (s.ssubst t) (K.star F)) :=
  Graded.CDerOn.proof_ssubstOn_frame_lab H hsub hR hs hμ F ht

/-- **(S4) Substitution for the stoup, with its conclusion in a set of rules**, in a region.  From
`Γ | k : L ⊢ᵐ' t : M`, derived with the rules `R`, and `Γ | k' : M ⊢ᵐ r : P ! ε`, derived with
rules of `R` that have neither `then` nor `ro-inv`, with `μ'` below `μ`:
`Γ | k : L ⊢ᵐ' r[t/k'] : P ! ε` with the rules `R`, which are rules for (S4). -/
theorem Graded.CDerOn.ssubstOn_reg {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : Graded.CDerOn Sg 𝓔 Ax R₁ (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L t M)) : Graded.CDerOn Sg 𝓔 Ax R (.reg μ' L (r.ssubst t) P ε) :=
  Graded.CDerOn.proof_ssubstOn_reg H hsub hR hr hμ ht

/-- **(S4) Substitution for the stoup, with its conclusion in a set of rules**, in a label
term. -/
theorem Graded.CDerOn.ssubstOn_lab {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : Graded.CDerOn Sg 𝓔 Ax R₁ (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L t M)) : Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L (s.ssubst t) K) :=
  Graded.CDerOn.proof_ssubstOn_lab H hsub hR hs hμ ht

end On

variable (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax)
  (hR : ∀ c, R false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv)

include hlaw hR

/-- (S4) with a frame, for a region: the label term has the type of the stoup beside `F`. -/
theorem Graded.CDerOn.ssubst_frame_reg {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : Graded.CDerOn Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ) (F : CAssnD16 T Γ)
    (ht : Graded.CDer Sg 𝓔 Ax (.lab μ' L t (M.star F))) :
    Graded.CDer Sg 𝓔 Ax (.reg μ' L (r.ssubst t) (P.star F) ε) :=
  (hr.ssubstOn_frame_reg (.all hlaw) (fun _ _ _ => trivial) hR hμ F ht.toOn).toCDer

/-- (S4) with a frame, for a label term. -/
theorem Graded.CDerOn.ssubst_frame_lab {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : Graded.CDerOn Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ) (F : CAssnD16 T Γ)
    (ht : Graded.CDer Sg 𝓔 Ax (.lab μ' L t (M.star F))) :
    Graded.CDer Sg 𝓔 Ax (.lab μ' L (s.ssubst t) (K.star F)) :=
  (hs.ssubstOn_frame_lab (.all hlaw) (fun _ _ _ => trivial) hR hμ F ht.toOn).toCDer

/-- **(S4) Substitution for the stoup**, in a region.  From `Γ | k : L ⊢ᵐ' t : M` and
`Γ | k' : M ⊢ᵐ r : P ! ε`, derived with neither `then` nor `ro-inv`, with `μ'` below `μ`:
`Γ | k : L ⊢ᵐ' r[t/k'] : P ! ε`.  The effect is that of `r`. -/
theorem Graded.CDerOn.ssubst_reg {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : Graded.CDerOn Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : Graded.CDer Sg 𝓔 Ax (.lab μ' L t M)) : Graded.CDer Sg 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  Graded.CDerOn.proof_ssubst_reg hlaw hR hr hμ ht

/-- **(S4) Substitution for the stoup**, in a label term.  From `Γ | k : L ⊢ᵐ' t : M` and
`Γ | k' : M ⊢ᵐ s : K`, derived with neither `then` nor `ro-inv`, with `μ'` below `μ`:
`Γ | k : L ⊢ᵐ' s[t/k'] : K`. -/
theorem Graded.CDerOn.ssubst_lab {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : Graded.CDerOn Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : Graded.CDer Sg 𝓔 Ax (.lab μ' L t M)) : Graded.CDer Sg 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  Graded.CDerOn.proof_ssubst_lab hlaw hR hs hμ ht

/-- **(S4) Substitution for the stoup, for equations**, in a region.  From `t = t' : M` and
`r = r' : P`, with the typings of the four terms: `r[t/k'] = r'[t'/k'] : P`.  The typings are
hypotheses: a derivation of an equation does not give them, since an equation does not depend on
the effects of its label types (the rule `eff`). -/
theorem Graded.CDerOn.ssubst_eqReg {b : Bool} {t' : CTm9BA T Γ ξ l₀ (.lab l)} {r r' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ} (ht : Graded.CDer Sg 𝓔 Ax (.lab .part L t M))
    (ht' : Graded.CDer Sg 𝓔 Ax (.lab .part L t' M)) (hr : Graded.CDerOn Sg 𝓔 Ax R (.reg .part M r P ε))
    (hr' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part M r' P ε')) (et : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M))
    (er : Graded.CDer Sg 𝓔 Ax (.eqReg b M r r' P)) :
    Graded.CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  Graded.CDerOn.proof_ssubst_eqReg hlaw hR ht ht' hr hr' et er

/-- **(S4) Substitution for the stoup, for equations**, in a label term.  From `t = t' : M` and
`s = s' : K`, with the typings of the four terms: `s[t/k'] = s'[t'/k'] : K`. -/
theorem Graded.CDerOn.ssubst_eqLab {b : Bool} {t' : CTm9BA T Γ ξ l₀ (.lab l)} {s s' : CTm9BA T Γ ξ l (.lab k)}
    {K : LTyRD16 T.parts Γ k} (ht : Graded.CDer Sg 𝓔 Ax (.lab .part L t M))
    (ht' : Graded.CDer Sg 𝓔 Ax (.lab .part L t' M)) (hs : Graded.CDerOn Sg 𝓔 Ax R (.lab .part M s K))
    (hs' : Graded.CDerOn Sg 𝓔 Ax R (.lab .part M s' K)) (et : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M))
    (es : Graded.CDer Sg 𝓔 Ax (.eqLab b M s s' K)) :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  Graded.CDerOn.proof_ssubst_eqLab hlaw hR ht ht' hs hs' et es

end Statements

end Ref

end SSA
