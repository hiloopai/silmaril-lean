module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaThen.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.MetaThen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaThen.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- The first half of what (S13) says of a judgement. -/
theorem CJudg9BA.ThenOK.der {R : Bool → CRuleD16 → Prop} {j : CJudg9BA T 𝓔} (h : j.ThenOK Sg Ax R) :
    CDerOn9BA Sg 𝓔 Ax R j :=
  CJudg9BA.ThenOK.proof_der h

/-- `sub-effect` -/
local macro "se" : term => `((Or.inr (Or.inl ⟨rfl, rfl⟩) : CRuleD16.NoThen _ false CRuleD16.subEffectReg))

/-- (S13), in the form of the induction. -/
theorem CDerOn9BA.thenOK {R : Bool → CRuleD16 → Prop} {j : CJudg9BA T 𝓔}
    (h : CDerOn9BA Sg 𝓔 Ax R j) : j.ThenOK Sg Ax (CRuleD16.NoThen R) :=
  CDerOn9BA.proof_thenOK h

section Statements

variable {R : Bool → CRuleD16 → Prop}

/-- then, for a region, is admissible in the system without it. -/
theorem CDerOn9BA.then_reg {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε)) (δ : 𝓔.E Γ) :
    CDerOn9BA Sg 𝓔 Ax (CRuleD16.NoThen R) (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ)) :=
  h.thenOK.2 δ

/-- then, for a label term, is admissible in the system without it. -/
theorem CDerOn9BA.then_lab {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CDerOn9BA Sg 𝓔 Ax R (.lab μ L t M))
    (δ : 𝓔.E Γ) :
    CDerOn9BA Sg 𝓔 Ax (CRuleD16.NoThen R) (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ))) :=
  h.thenOK.2 δ

/-- **(S13) `then` is admissible.**  A judgement derivable with the rules `R`, of typing or of
equality, is derivable with the rules of `R` other than `then`, and `sub-effect`; where `R` has
`eq-effect`, and the rules `eff` of equations. -/
theorem CDerOn9BA.noThen {j : CJudg9BA T 𝓔} (h : CDerOn9BA Sg 𝓔 Ax R j) :
    CDerOn9BA Sg 𝓔 Ax (CRuleD16.NoThen R) j :=
  CDerOn9BA.proof_noThen h

/-- (S13), for all the rules: a judgement is derivable if and only if it is derivable without
`then`. -/
theorem cDer_iff_noThen9BA {j : CJudg9BA T 𝓔} :
    CDer9BA Sg 𝓔 Ax j ↔ CDerOn9BA Sg 𝓔 Ax (fun _ c => c ≠ .thenReg ∧ c ≠ .thenLab) j :=
  proof_cDer_iff_noThen9BA

variable {μ μ' : Mode} {l₀ l k : S.LTy} {L : LTyRD16 T.parts Γ l₀} {M : LTyRD16 T.parts Γ l}
  {t : CTm9BA T Γ ξ l₀ (.lab l)}

section On

variable {R' : Bool → CRuleD16 → Prop} (H : StoupRules9BA Sg 𝓔 Ax R') (hsub : ∀ b c, R b c → R' b c)

include H hsub in
/-- Rules for (S4) that have those of `R` have the rules that (S13) puts for `then`. -/
theorem StoupRules9BA.noThen_sub : ∀ b c, CRuleD16.NoThen R b c → R' b c :=
  StoupRules9BA.proof_noThen_sub H hsub

variable (hR : ¬ R false .roInv)

include H hsub hR

/-- **(S4) Substitution for the stoup, with its conclusion in a set of rules**, in a region, with
(S13) first: the derivation of `r`, with the rules `R`, may use `then`, and does not use `ro-inv`;
`t` is typed with the rules `R'`, which have those of `R` and are rules for (S4), and so is
`r[t/k']`. -/
theorem CDerOn9BA.ssubstOn_reg_of_noRoInv {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn9BA Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDerOn9BA Sg 𝓔 Ax R' (.lab μ' L t M)) : CDerOn9BA Sg 𝓔 Ax R' (.reg μ' L (r.ssubst t) P ε) :=
  hr.noThen.ssubstOn_reg H (H.noThen_sub hsub) (CRuleD16.NoThen.noRoInv hR) hμ ht

/-- **(S4) Substitution for the stoup, with its conclusion in a set of rules**, in a label term,
with (S13) first. -/
theorem CDerOn9BA.ssubstOn_lab_of_noRoInv {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : CDerOn9BA Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDerOn9BA Sg 𝓔 Ax R' (.lab μ' L t M)) : CDerOn9BA Sg 𝓔 Ax R' (.lab μ' L (s.ssubst t) K) :=
  hs.noThen.ssubstOn_lab H (H.noThen_sub hsub) (CRuleD16.NoThen.noRoInv hR) hμ ht

end On

variable (hlaw : CLaw9BA.SubstClosed 𝓔 Ax) (hR : ¬ R false .roInv)

include hlaw hR

/-- **(S4) Substitution for the stoup**, in a region, with (S13) first: the derivation of `r` may
use `then`, and does not use `ro-inv`. -/
theorem CDerOn9BA.ssubst_reg_of_noRoInv {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn9BA Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDer9BA Sg 𝓔 Ax (.lab μ' L t M)) : CDer9BA Sg 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  hr.noThen.ssubst_reg hlaw (CRuleD16.NoThen.noRoInv hR) hμ ht

/-- **(S4) Substitution for the stoup**, in a label term, with (S13) first. -/
theorem CDerOn9BA.ssubst_lab_of_noRoInv {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : CDerOn9BA Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDer9BA Sg 𝓔 Ax (.lab μ' L t M)) : CDer9BA Sg 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  hs.noThen.ssubst_lab hlaw (CRuleD16.NoThen.noRoInv hR) hμ ht

/-- **(S4) Substitution for the stoup, for equations**, in a region, with (S13) first: from
`t = t' : M` and `r = r' : P`, with the typings of the four terms, those of `r` and `r'` without
`ro-inv`: `r[t/k'] = r'[t'/k'] : P`. -/
theorem CDerOn9BA.ssubst_eqReg_of_noRoInv {b : Bool} {t' : CTm9BA T Γ ξ l₀ (.lab l)}
    {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (ht : CDer9BA Sg 𝓔 Ax (.lab .part L t M)) (ht' : CDer9BA Sg 𝓔 Ax (.lab .part L t' M))
    (hr : CDerOn9BA Sg 𝓔 Ax R (.reg .part M r P ε)) (hr' : CDerOn9BA Sg 𝓔 Ax R (.reg .part M r' P ε'))
    (et : CDer9BA Sg 𝓔 Ax (.eqLab b L t t' M)) (er : CDer9BA Sg 𝓔 Ax (.eqReg b M r r' P)) :
    CDer9BA Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOn9BA.ssubst_eqReg hlaw (CRuleD16.NoThen.noRoInv hR) ht ht' hr.noThen hr'.noThen et er

/-- **(S4) Substitution for the stoup, for equations**, in a label term, with (S13) first. -/
theorem CDerOn9BA.ssubst_eqLab_of_noRoInv {b : Bool} {t' : CTm9BA T Γ ξ l₀ (.lab l)}
    {s s' : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (ht : CDer9BA Sg 𝓔 Ax (.lab .part L t M)) (ht' : CDer9BA Sg 𝓔 Ax (.lab .part L t' M))
    (hs : CDerOn9BA Sg 𝓔 Ax R (.lab .part M s K)) (hs' : CDerOn9BA Sg 𝓔 Ax R (.lab .part M s' K))
    (et : CDer9BA Sg 𝓔 Ax (.eqLab b L t t' M)) (es : CDer9BA Sg 𝓔 Ax (.eqLab b M s s' K)) :
    CDer9BA Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOn9BA.ssubst_eqLab hlaw (CRuleD16.NoThen.noRoInv hR) ht ht' hs.noThen hs'.noThen et es

end Statements

end Ref

end SSA
