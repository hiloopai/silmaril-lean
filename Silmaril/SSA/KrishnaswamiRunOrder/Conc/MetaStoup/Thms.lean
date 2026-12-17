module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaStoup.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.MetaStoup

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaStoup.lean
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
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

/-- All the rules are rules for (S4), where the laws are closed under substitution. -/
theorem StoupRules.all (hlaw : CLaw.SubstClosed 𝓔 Ax) :
    StoupRules Sg 𝓔 Ax (fun _ _ => True) :=
  StoupRules.proof_all hlaw

/-- **A set of rules without `eq-effect` is a set of rules for (S4)**, if it has the structural
rules of the block and the rules of the partial mode.  Weakening is (S2) and `frame` is (S5), for
typing without `eq-effect`: neither asks anything of the laws. -/
theorem StoupRules.of_noEqEffect {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    (hP : CRuleD16.HasPart R) (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) :
    StoupRules Sg 𝓔 Ax R :=
  StoupRules.proof_of_noEqEffect hS hP hE hE'

/-- (S2) for a label term whose type is beside a frame. -/
theorem StoupRules.wk_star {R : Bool → CRuleD16 → Prop} (H : StoupRules Sg 𝓔 Ax R) {μ : Mode}
    {l k : S.LTy} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    {F : CAssn T Γ} (h : CDerOn Sg 𝓔 Ax R (.lab μ L t (M.star F))) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk (M.wk.star F.wk)) :=
  StoupRules.proof_wk_star H h A

/-- (S2), by a ghost variable, for a label term whose type is beside a frame. -/
theorem StoupRules.wkG_star {R : Bool → CRuleD16 → Prop} (H : StoupRules Sg 𝓔 Ax R) {μ : Mode}
    {l k : S.LTy} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    {F : CAssn T Γ} (h : CDerOn Sg 𝓔 Ax R (.lab μ L t (M.star F))) (A : S.Ty) :
    CDerOn Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wkG (M.wk.star F.wk)) :=
  StoupRules.proof_wkG_star H h A

/-- (S4), in the form of the induction: the region or label term is derived with the rules `R₁`,
which have neither `then` nor `ro-inv`, and the conclusion is in the rules `R`, which have those
of `R₁` and are rules for (S4). -/
theorem CDerOn.stoupOK {R₁ R : Bool → CRuleD16 → Prop} (H : StoupRules Sg 𝓔 Ax R)
    (hsub : ∀ b c, R₁ b c → R b c)
    (hR : ∀ c, R₁ false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R₁ j) : CJudg.StoupOK Sg Ax R j :=
  CDerOn.proof_stoupOK H hsub hR h

section Statements

variable {R₁ R : Bool → CRuleD16 → Prop} {μ μ' : Mode} {l₀ l k : S.LTy}
  {L : LTyR T.parts Γ l₀} {M : LTyR T.parts Γ l} {t : CTm T Γ ξ l₀ (.lab l)}

section On

variable (H : StoupRules Sg 𝓔 Ax R) (hsub : ∀ b c, R₁ b c → R b c)
  (hR : ∀ c, R₁ false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv)

include H hsub hR

/-- (S4) with a frame, for a region, with its conclusion in the rules `R`: the label term has the
type of the stoup beside `F`. -/
theorem CDerOn.ssubstOn_frame_reg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn Sg 𝓔 Ax R₁ (.reg μ M r P ε)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDerOn Sg 𝓔 Ax R (.lab μ' L t (M.star F))) :
    CDerOn Sg 𝓔 Ax R (.reg μ' L (r.ssubst t) (P.star F) ε) :=
  CDerOn.proof_ssubstOn_frame_reg H hsub hR hr hμ F ht

/-- (S4) with a frame, for a label term, with its conclusion in the rules `R`. -/
theorem CDerOn.ssubstOn_frame_lab {s : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn Sg 𝓔 Ax R₁ (.lab μ M s K)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDerOn Sg 𝓔 Ax R (.lab μ' L t (M.star F))) :
    CDerOn Sg 𝓔 Ax R (.lab μ' L (s.ssubst t) (K.star F)) :=
  CDerOn.proof_ssubstOn_frame_lab H hsub hR hs hμ F ht

/-- **(S4) Substitution for the stoup, with its conclusion in a set of rules**, in a region.  From
`Γ | k : L ⊢ᵐ' t : M`, derived with the rules `R`, and `Γ | k' : M ⊢ᵐ r : P ! ε`, derived with
rules of `R` that have neither `then` nor `ro-inv`, with `μ'` below `μ`:
`Γ | k : L ⊢ᵐ' r[t/k'] : P ! ε` with the rules `R`, which are rules for (S4). -/
theorem CDerOn.ssubstOn_reg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn Sg 𝓔 Ax R₁ (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDerOn Sg 𝓔 Ax R (.lab μ' L t M)) : CDerOn Sg 𝓔 Ax R (.reg μ' L (r.ssubst t) P ε) :=
  CDerOn.proof_ssubstOn_reg H hsub hR hr hμ ht

/-- **(S4) Substitution for the stoup, with its conclusion in a set of rules**, in a label
term. -/
theorem CDerOn.ssubstOn_lab {s : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn Sg 𝓔 Ax R₁ (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDerOn Sg 𝓔 Ax R (.lab μ' L t M)) : CDerOn Sg 𝓔 Ax R (.lab μ' L (s.ssubst t) K) :=
  CDerOn.proof_ssubstOn_lab H hsub hR hs hμ ht

end On

variable (hlaw : CLaw.SubstClosed 𝓔 Ax)
  (hR : ∀ c, R false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv)

include hlaw hR

/-- (S4) with a frame, for a region: the label term has the type of the stoup beside `F`. -/
theorem CDerOn.ssubst_frame_reg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDer Sg 𝓔 Ax (.lab μ' L t (M.star F))) :
    CDer Sg 𝓔 Ax (.reg μ' L (r.ssubst t) (P.star F) ε) :=
  (hr.ssubstOn_frame_reg (.all hlaw) (fun _ _ _ => trivial) hR hμ F ht.toOn).toCDer

/-- (S4) with a frame, for a label term. -/
theorem CDerOn.ssubst_frame_lab {s : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDer Sg 𝓔 Ax (.lab μ' L t (M.star F))) :
    CDer Sg 𝓔 Ax (.lab μ' L (s.ssubst t) (K.star F)) :=
  (hs.ssubstOn_frame_lab (.all hlaw) (fun _ _ _ => trivial) hR hμ F ht.toOn).toCDer

/-- **(S4) Substitution for the stoup**, in a region.  From `Γ | k : L ⊢ᵐ' t : M` and
`Γ | k' : M ⊢ᵐ r : P ! ε`, derived with neither `then` nor `ro-inv`, with `μ'` below `μ`:
`Γ | k : L ⊢ᵐ' r[t/k'] : P ! ε`.  The effect is that of `r`. -/
theorem CDerOn.ssubst_reg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDer Sg 𝓔 Ax (.lab μ' L t M)) : CDer Sg 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  CDerOn.proof_ssubst_reg hlaw hR hr hμ ht

/-- **(S4) Substitution for the stoup**, in a label term.  From `Γ | k : L ⊢ᵐ' t : M` and
`Γ | k' : M ⊢ᵐ s : K`, derived with neither `then` nor `ro-inv`, with `μ'` below `μ`:
`Γ | k : L ⊢ᵐ' s[t/k'] : K`. -/
theorem CDerOn.ssubst_lab {s : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDer Sg 𝓔 Ax (.lab μ' L t M)) : CDer Sg 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  CDerOn.proof_ssubst_lab hlaw hR hs hμ ht

/-- **(S4) Substitution for the stoup, for equations**, in a region.  From `t = t' : M` and
`r = r' : P`, with the typings of the four terms: `r[t/k'] = r'[t'/k'] : P`.  The typings are
hypotheses: a derivation of an equation does not give them, since an equation does not depend on
the effects of its label types (the rule `eff`). -/
theorem CDerOn.ssubst_eqReg {b : Bool} {t' : CTm T Γ ξ l₀ (.lab l)} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} (ht : CDer Sg 𝓔 Ax (.lab .part L t M))
    (ht' : CDer Sg 𝓔 Ax (.lab .part L t' M)) (hr : CDerOn Sg 𝓔 Ax R (.reg .part M r P ε))
    (hr' : CDerOn Sg 𝓔 Ax R (.reg .part M r' P ε')) (et : CDer Sg 𝓔 Ax (.eqLab b L t t' M))
    (er : CDer Sg 𝓔 Ax (.eqReg b M r r' P)) :
    CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOn.proof_ssubst_eqReg hlaw hR ht ht' hr hr' et er

/-- **(S4) Substitution for the stoup, for equations**, in a label term.  From `t = t' : M` and
`s = s' : K`, with the typings of the four terms: `s[t/k'] = s'[t'/k'] : K`. -/
theorem CDerOn.ssubst_eqLab {b : Bool} {t' : CTm T Γ ξ l₀ (.lab l)} {s s' : CTm T Γ ξ l (.lab k)}
    {K : LTyR T.parts Γ k} (ht : CDer Sg 𝓔 Ax (.lab .part L t M))
    (ht' : CDer Sg 𝓔 Ax (.lab .part L t' M)) (hs : CDerOn Sg 𝓔 Ax R (.lab .part M s K))
    (hs' : CDerOn Sg 𝓔 Ax R (.lab .part M s' K)) (et : CDer Sg 𝓔 Ax (.eqLab b L t t' M))
    (es : CDer Sg 𝓔 Ax (.eqLab b M s s' K)) :
    CDer Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOn.proof_ssubst_eqLab hlaw hR ht ht' hs hs' et es

end Statements

end Ref

end SSA.RunOrder
