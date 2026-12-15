module

public import Silmaril.SSA.Krishnaswami.Conc.MetaStoup.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaStoup

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStoup.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- (S4), in the form of the induction. -/
theorem CDerOn.stoupOK {R : CRule → Prop} (hlaw : CLaw.SubstClosed 𝓔 Ax)
    (hR : ∀ c, R c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : j.StoupOK Sg Ax :=
  CDerOn.proof_stoupOK hlaw hR h

section Statements

variable {R : CRule → Prop} (hlaw : CLaw.SubstClosed 𝓔 Ax)
  (hR : ∀ c, R c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv) {μ μ' : Mode} {l₀ l k : S.LTy}
  {L : LTyR T.parts Γ l₀} {M : LTyR T.parts Γ l} {t : CTm T Γ l₀ (.lab l)}

include hlaw hR

/-- (S4) with a frame, for a region: the label term has the type of the stoup beside `F`. -/
theorem CDerOn.ssubst_frame_reg {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDer Sg 𝓔 Ax (.lab μ' L t (M.star F))) :
    CDer Sg 𝓔 Ax (.reg μ' L (r.ssubst t) (P.star F) ε) :=
  CDerOn.proof_ssubst_frame_reg hlaw hR hr hμ F ht

/-- (S4) with a frame, for a label term. -/
theorem CDerOn.ssubst_frame_lab {s : CTm T Γ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDer Sg 𝓔 Ax (.lab μ' L t (M.star F))) :
    CDer Sg 𝓔 Ax (.lab μ' L (s.ssubst t) (K.star F)) :=
  CDerOn.proof_ssubst_frame_lab hlaw hR hs hμ F ht

/-- **(S4) Substitution for the stoup**, in a region.  From `Γ | k : L ⊢ᵐ' t : M` and
`Γ | k' : M ⊢ᵐ r : P ! ε`, derived with neither `then` nor `ro-inv`, with `μ'` below `μ`:
`Γ | k : L ⊢ᵐ' r[t/k'] : P ! ε`.  The effect is that of `r`. -/
theorem CDerOn.ssubst_reg {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDer Sg 𝓔 Ax (.lab μ' L t M)) : CDer Sg 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  CDerOn.proof_ssubst_reg hlaw hR hr hμ ht

/-- **(S4) Substitution for the stoup**, in a label term.  From `Γ | k : L ⊢ᵐ' t : M` and
`Γ | k' : M ⊢ᵐ s : K`, derived with neither `then` nor `ro-inv`, with `μ'` below `μ`:
`Γ | k : L ⊢ᵐ' s[t/k'] : K`. -/
theorem CDerOn.ssubst_lab {s : CTm T Γ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDer Sg 𝓔 Ax (.lab μ' L t M)) : CDer Sg 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  CDerOn.proof_ssubst_lab hlaw hR hs hμ ht

/-- **(S4) Substitution for the stoup, for equations**, in a region.  From `t = t' : M` and
`r = r' : P`, with the typings of the four terms: `r[t/k'] = r'[t'/k'] : P`.  The typings are
hypotheses: a derivation of an equation does not give them, since an equation does not depend on
the effects of its label types (the rule `eff`). -/
theorem CDerOn.ssubst_eqReg {b : Bool} {t' : CTm T Γ l₀ (.lab l)} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} (ht : CDer Sg 𝓔 Ax (.lab .part L t M))
    (ht' : CDer Sg 𝓔 Ax (.lab .part L t' M)) (hr : CDerOn Sg 𝓔 Ax R (.reg .part M r P ε))
    (hr' : CDerOn Sg 𝓔 Ax R (.reg .part M r' P ε')) (et : CDer Sg 𝓔 Ax (.eqLab b L t t' M))
    (er : CDer Sg 𝓔 Ax (.eqReg b M r r' P)) :
    CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOn.proof_ssubst_eqReg hlaw hR ht ht' hr hr' et er

/-- **(S4) Substitution for the stoup, for equations**, in a label term.  From `t = t' : M` and
`s = s' : K`, with the typings of the four terms: `s[t/k'] = s'[t'/k'] : K`. -/
theorem CDerOn.ssubst_eqLab {b : Bool} {t' : CTm T Γ l₀ (.lab l)} {s s' : CTm T Γ l (.lab k)}
    {K : LTyR T.parts Γ k} (ht : CDer Sg 𝓔 Ax (.lab .part L t M))
    (ht' : CDer Sg 𝓔 Ax (.lab .part L t' M)) (hs : CDerOn Sg 𝓔 Ax R (.lab .part M s K))
    (hs' : CDerOn Sg 𝓔 Ax R (.lab .part M s' K)) (et : CDer Sg 𝓔 Ax (.eqLab b L t t' M))
    (es : CDer Sg 𝓔 Ax (.eqLab b M s s' K)) :
    CDer Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOn.proof_ssubst_eqLab hlaw hR ht ht' hs hs' et es

end Statements

end Ref

end SSA
