module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaStoup.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaStoup

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStoup.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- (S4), in the form of the induction. -/
theorem CDerOnRev.stoupOK {R : CRuleRev → Prop} (hlaw : CLawRev.SubstClosed 𝓔 Ax)
    (hR : ∀ c, R c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv) {j : CJudgRev T 𝓔}
    (h : CDerOnRev Sg 𝓔 Ax R j) : j.StoupOK Sg Ax :=
  CDerOnRev.proof_stoupOK hlaw hR h

section Statements

variable {R : CRuleRev → Prop} (hlaw : CLawRev.SubstClosed 𝓔 Ax)
  (hR : ∀ c, R c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv) {μ μ' : Mode} {l₀ l k : S.LTy}
  {L : LTyR T.parts Γ l₀} {M : LTyR T.parts Γ l} {t : CTm T Γ l₀ (.lab l)}

include hlaw hR

/-- (S4) with a frame, for a region: the label term has the type of the stoup beside `F`. -/
theorem CDerOnRev.ssubst_frame_reg {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOnRev Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDerRev Sg 𝓔 Ax (.lab μ' L t (M.star F))) :
    CDerRev Sg 𝓔 Ax (.reg μ' L (r.ssubst t) (P.star F) ε) :=
  CDerOnRev.proof_ssubst_frame_reg hlaw hR hr hμ F ht

/-- (S4) with a frame, for a label term. -/
theorem CDerOnRev.ssubst_frame_lab {s : CTm T Γ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOnRev Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDerRev Sg 𝓔 Ax (.lab μ' L t (M.star F))) :
    CDerRev Sg 𝓔 Ax (.lab μ' L (s.ssubst t) (K.star F)) :=
  CDerOnRev.proof_ssubst_frame_lab hlaw hR hs hμ F ht

/-- **(S4) Substitution for the stoup**, in a region.  From `Γ | k : L ⊢ᵐ' t : M` and
`Γ | k' : M ⊢ᵐ r : P ! ε`, derived with neither `then` nor `ro-inv`, with `μ'` below `μ`:
`Γ | k : L ⊢ᵐ' r[t/k'] : P ! ε`.  The effect is that of `r`. -/
theorem CDerOnRev.ssubst_reg {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOnRev Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDerRev Sg 𝓔 Ax (.lab μ' L t M)) : CDerRev Sg 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  CDerOnRev.proof_ssubst_reg hlaw hR hr hμ ht

/-- **(S4) Substitution for the stoup**, in a label term.  From `Γ | k : L ⊢ᵐ' t : M` and
`Γ | k' : M ⊢ᵐ s : K`, derived with neither `then` nor `ro-inv`, with `μ'` below `μ`:
`Γ | k : L ⊢ᵐ' s[t/k'] : K`. -/
theorem CDerOnRev.ssubst_lab {s : CTm T Γ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOnRev Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDerRev Sg 𝓔 Ax (.lab μ' L t M)) : CDerRev Sg 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  CDerOnRev.proof_ssubst_lab hlaw hR hs hμ ht

/-- **(S4) Substitution for the stoup, for equations**, in a region.  From `t = t' : M` and
`r = r' : P`, with the typings of the four terms: `r[t/k'] = r'[t'/k'] : P`.  The typings are
hypotheses: a derivation of an equation does not give them, since an equation does not depend on
the effects of its label types (the rule `eff`). -/
theorem CDerOnRev.ssubst_eqReg {b : Bool} {t' : CTm T Γ l₀ (.lab l)} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} (ht : CDerRev Sg 𝓔 Ax (.lab .part L t M))
    (ht' : CDerRev Sg 𝓔 Ax (.lab .part L t' M)) (hr : CDerOnRev Sg 𝓔 Ax R (.reg .part M r P ε))
    (hr' : CDerOnRev Sg 𝓔 Ax R (.reg .part M r' P ε')) (et : CDerRev Sg 𝓔 Ax (.eqLab b L t t' M))
    (er : CDerRev Sg 𝓔 Ax (.eqReg b M r r' P)) :
    CDerRev Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOnRev.proof_ssubst_eqReg hlaw hR ht ht' hr hr' et er

/-- **(S4) Substitution for the stoup, for equations**, in a label term.  From `t = t' : M` and
`s = s' : K`, with the typings of the four terms: `s[t/k'] = s'[t'/k'] : K`. -/
theorem CDerOnRev.ssubst_eqLab {b : Bool} {t' : CTm T Γ l₀ (.lab l)} {s s' : CTm T Γ l (.lab k)}
    {K : LTyR T.parts Γ k} (ht : CDerRev Sg 𝓔 Ax (.lab .part L t M))
    (ht' : CDerRev Sg 𝓔 Ax (.lab .part L t' M)) (hs : CDerOnRev Sg 𝓔 Ax R (.lab .part M s K))
    (hs' : CDerOnRev Sg 𝓔 Ax R (.lab .part M s' K)) (et : CDerRev Sg 𝓔 Ax (.eqLab b L t t' M))
    (es : CDerRev Sg 𝓔 Ax (.eqLab b M s s' K)) :
    CDerRev Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOnRev.proof_ssubst_eqLab hlaw hR ht ht' hs hs' et es

end Statements

end Ref

end SSA
