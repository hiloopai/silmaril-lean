module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaStoup.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.MetaStoup

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStoup.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}

/-- All the rules are rules for (S4), where the laws are closed under substitution. -/
theorem StoupRules9BA.all (hlaw : CLaw9BA.SubstClosed 𝓔 Ax) :
    StoupRules9BA Sg 𝓔 Ax (fun _ _ => True) :=
  StoupRules9BA.proof_all hlaw

/-- **A set of rules without `eq-effect` is a set of rules for (S4)**, if it has the structural
rules of the block and the rules of the partial mode.  Weakening is (S2) and `frame` is (S5), for
typing without `eq-effect`: neither asks anything of the laws. -/
theorem StoupRules9BA.of_noEqEffect {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    (hP : CRuleD16.HasPart R) (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) :
    StoupRules9BA Sg 𝓔 Ax R :=
  StoupRules9BA.proof_of_noEqEffect hS hP hE hE'

/-- (S2) for a label term whose type is beside a frame. -/
theorem StoupRules9BA.wk_star {R : Bool → CRuleD16 → Prop} (H : StoupRules9BA Sg 𝓔 Ax R) {μ : Mode}
    {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    {F : CAssnD16 T Γ} (h : CDerOn9BA Sg 𝓔 Ax R (.lab μ L t (M.star F))) (A : S.Ty) :
    CDerOn9BA Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk (M.wk.star F.wk)) :=
  StoupRules9BA.proof_wk_star H h A

/-- (S2), by a ghost variable, for a label term whose type is beside a frame. -/
theorem StoupRules9BA.wkG_star {R : Bool → CRuleD16 → Prop} (H : StoupRules9BA Sg 𝓔 Ax R) {μ : Mode}
    {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    {F : CAssnD16 T Γ} (h : CDerOn9BA Sg 𝓔 Ax R (.lab μ L t (M.star F))) (A : S.Ty) :
    CDerOn9BA Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wkG (M.wk.star F.wk)) :=
  StoupRules9BA.proof_wkG_star H h A

/-- (S4), in the form of the induction: the region or label term is derived with the rules `R₁`,
which have neither `then` nor `ro-inv`, and the conclusion is in the rules `R`, which have those
of `R₁` and are rules for (S4). -/
theorem CDerOn9BA.stoupOK {R₁ R : Bool → CRuleD16 → Prop} (H : StoupRules9BA Sg 𝓔 Ax R)
    (hsub : ∀ b c, R₁ b c → R b c)
    (hR : ∀ c, R₁ false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv) {j : CJudg9BA T 𝓔}
    (h : CDerOn9BA Sg 𝓔 Ax R₁ j) : j.StoupOK Sg Ax R :=
  CDerOn9BA.proof_stoupOK H hsub hR h

section Statements

variable {R₁ R : Bool → CRuleD16 → Prop} {μ μ' : Mode} {l₀ l k : S.LTy}
  {L : LTyRD16 T.parts Γ l₀} {M : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l₀ (.lab l)}

section On

variable (H : StoupRules9BA Sg 𝓔 Ax R) (hsub : ∀ b c, R₁ b c → R b c)
  (hR : ∀ c, R₁ false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv)

include H hsub hR

/-- (S4) with a frame, for a region, with its conclusion in the rules `R`: the label term has the
type of the stoup beside `F`. -/
theorem CDerOn9BA.ssubstOn_frame_reg {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn9BA Sg 𝓔 Ax R₁ (.reg μ M r P ε)) (hμ : Mode.Below μ' μ) (F : CAssnD16 T Γ)
    (ht : CDerOn9BA Sg 𝓔 Ax R (.lab μ' L t (M.star F))) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ' L (r.ssubst t) (P.star F) ε) :=
  CDerOn9BA.proof_ssubstOn_frame_reg H hsub hR hr hμ F ht

/-- (S4) with a frame, for a label term, with its conclusion in the rules `R`. -/
theorem CDerOn9BA.ssubstOn_frame_lab {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : CDerOn9BA Sg 𝓔 Ax R₁ (.lab μ M s K)) (hμ : Mode.Below μ' μ) (F : CAssnD16 T Γ)
    (ht : CDerOn9BA Sg 𝓔 Ax R (.lab μ' L t (M.star F))) :
    CDerOn9BA Sg 𝓔 Ax R (.lab μ' L (s.ssubst t) (K.star F)) :=
  CDerOn9BA.proof_ssubstOn_frame_lab H hsub hR hs hμ F ht

/-- **(S4) Substitution for the stoup, with its conclusion in a set of rules**, in a region.  From
`Γ | k : L ⊢ᵐ' t : M`, derived with the rules `R`, and `Γ | k' : M ⊢ᵐ r : P ! ε`, derived with
rules of `R` that have neither `then` nor `ro-inv`, with `μ'` below `μ`:
`Γ | k : L ⊢ᵐ' r[t/k'] : P ! ε` with the rules `R`, which are rules for (S4). -/
theorem CDerOn9BA.ssubstOn_reg {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn9BA Sg 𝓔 Ax R₁ (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDerOn9BA Sg 𝓔 Ax R (.lab μ' L t M)) : CDerOn9BA Sg 𝓔 Ax R (.reg μ' L (r.ssubst t) P ε) :=
  CDerOn9BA.proof_ssubstOn_reg H hsub hR hr hμ ht

/-- **(S4) Substitution for the stoup, with its conclusion in a set of rules**, in a label
term. -/
theorem CDerOn9BA.ssubstOn_lab {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : CDerOn9BA Sg 𝓔 Ax R₁ (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDerOn9BA Sg 𝓔 Ax R (.lab μ' L t M)) : CDerOn9BA Sg 𝓔 Ax R (.lab μ' L (s.ssubst t) K) :=
  CDerOn9BA.proof_ssubstOn_lab H hsub hR hs hμ ht

end On

variable (hlaw : CLaw9BA.SubstClosed 𝓔 Ax)
  (hR : ∀ c, R false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv)

include hlaw hR

/-- (S4) with a frame, for a region: the label term has the type of the stoup beside `F`. -/
theorem CDerOn9BA.ssubst_frame_reg {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn9BA Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ) (F : CAssnD16 T Γ)
    (ht : CDer9BA Sg 𝓔 Ax (.lab μ' L t (M.star F))) :
    CDer9BA Sg 𝓔 Ax (.reg μ' L (r.ssubst t) (P.star F) ε) :=
  (hr.ssubstOn_frame_reg (.all hlaw) (fun _ _ _ => trivial) hR hμ F ht.toOn).toCDer

/-- (S4) with a frame, for a label term. -/
theorem CDerOn9BA.ssubst_frame_lab {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : CDerOn9BA Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ) (F : CAssnD16 T Γ)
    (ht : CDer9BA Sg 𝓔 Ax (.lab μ' L t (M.star F))) :
    CDer9BA Sg 𝓔 Ax (.lab μ' L (s.ssubst t) (K.star F)) :=
  (hs.ssubstOn_frame_lab (.all hlaw) (fun _ _ _ => trivial) hR hμ F ht.toOn).toCDer

/-- **(S4) Substitution for the stoup**, in a region.  From `Γ | k : L ⊢ᵐ' t : M` and
`Γ | k' : M ⊢ᵐ r : P ! ε`, derived with neither `then` nor `ro-inv`, with `μ'` below `μ`:
`Γ | k : L ⊢ᵐ' r[t/k'] : P ! ε`.  The effect is that of `r`. -/
theorem CDerOn9BA.ssubst_reg {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn9BA Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDer9BA Sg 𝓔 Ax (.lab μ' L t M)) : CDer9BA Sg 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  CDerOn9BA.proof_ssubst_reg hlaw hR hr hμ ht

/-- **(S4) Substitution for the stoup**, in a label term.  From `Γ | k : L ⊢ᵐ' t : M` and
`Γ | k' : M ⊢ᵐ s : K`, derived with neither `then` nor `ro-inv`, with `μ'` below `μ`:
`Γ | k : L ⊢ᵐ' s[t/k'] : K`. -/
theorem CDerOn9BA.ssubst_lab {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : CDerOn9BA Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDer9BA Sg 𝓔 Ax (.lab μ' L t M)) : CDer9BA Sg 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  CDerOn9BA.proof_ssubst_lab hlaw hR hs hμ ht

/-- **(S4) Substitution for the stoup, for equations**, in a region.  From `t = t' : M` and
`r = r' : P`, with the typings of the four terms: `r[t/k'] = r'[t'/k'] : P`.  The typings are
hypotheses: a derivation of an equation does not give them, since an equation does not depend on
the effects of its label types (the rule `eff`). -/
theorem CDerOn9BA.ssubst_eqReg {b : Bool} {t' : CTm9BA T Γ ξ l₀ (.lab l)} {r r' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ} (ht : CDer9BA Sg 𝓔 Ax (.lab .part L t M))
    (ht' : CDer9BA Sg 𝓔 Ax (.lab .part L t' M)) (hr : CDerOn9BA Sg 𝓔 Ax R (.reg .part M r P ε))
    (hr' : CDerOn9BA Sg 𝓔 Ax R (.reg .part M r' P ε')) (et : CDer9BA Sg 𝓔 Ax (.eqLab b L t t' M))
    (er : CDer9BA Sg 𝓔 Ax (.eqReg b M r r' P)) :
    CDer9BA Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOn9BA.proof_ssubst_eqReg hlaw hR ht ht' hr hr' et er

/-- **(S4) Substitution for the stoup, for equations**, in a label term.  From `t = t' : M` and
`s = s' : K`, with the typings of the four terms: `s[t/k'] = s'[t'/k'] : K`. -/
theorem CDerOn9BA.ssubst_eqLab {b : Bool} {t' : CTm9BA T Γ ξ l₀ (.lab l)} {s s' : CTm9BA T Γ ξ l (.lab k)}
    {K : LTyRD16 T.parts Γ k} (ht : CDer9BA Sg 𝓔 Ax (.lab .part L t M))
    (ht' : CDer9BA Sg 𝓔 Ax (.lab .part L t' M)) (hs : CDerOn9BA Sg 𝓔 Ax R (.lab .part M s K))
    (hs' : CDerOn9BA Sg 𝓔 Ax R (.lab .part M s' K)) (et : CDer9BA Sg 𝓔 Ax (.eqLab b L t t' M))
    (es : CDer9BA Sg 𝓔 Ax (.eqLab b M s s' K)) :
    CDer9BA Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOn9BA.proof_ssubst_eqLab hlaw hR ht ht' hs hs' et es

end Statements

end Ref

end SSA
