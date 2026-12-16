module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaThen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.MetaThen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaThen.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- The first half of what (S13) says of a judgement. -/
theorem Graded.CJudg.ThenOK.der {R : Bool → CRuleD16 → Prop} {j : Graded.CJudg T 𝓔} (h : j.ThenOK Sg Ax R) :
    Graded.CDerOn Sg 𝓔 Ax R j :=
  Graded.CJudg.ThenOK.proof_der h

/-- `sub-effect` -/
local macro "se" : term => `((Or.inr (Or.inl ⟨rfl, rfl⟩) : CRuleD16.NoThen _ false CRuleD16.subEffectReg))

/-- (S13), in the form of the induction. -/
theorem Graded.CDerOn.thenOK {R : Bool → CRuleD16 → Prop} {j : Graded.CJudg T 𝓔}
    (h : Graded.CDerOn Sg 𝓔 Ax R j) : j.ThenOK Sg Ax (CRuleD16.NoThen R) :=
  Graded.CDerOn.proof_thenOK h

section Statements

variable {R : Bool → CRuleD16 → Prop}

/-- then, for a region, is admissible in the system without it. -/
theorem Graded.CDerOn.then_reg {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (δ : 𝓔.E Γ) :
    Graded.CDerOn Sg 𝓔 Ax (CRuleD16.NoThen R) (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ)) :=
  h.thenOK.2 δ

/-- then, for a label term, is admissible in the system without it. -/
theorem Graded.CDerOn.then_lab {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M))
    (δ : 𝓔.E Γ) :
    Graded.CDerOn Sg 𝓔 Ax (CRuleD16.NoThen R) (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ))) :=
  h.thenOK.2 δ

/-- **(S13) `then` is admissible.**  A judgement derivable with the rules `R`, of typing or of
equality, is derivable with the rules of `R` other than `then`, and `sub-effect`; where `R` has
`eq-effect`, and the rules `eff` of equations. -/
theorem Graded.CDerOn.noThen {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) :
    Graded.CDerOn Sg 𝓔 Ax (CRuleD16.NoThen R) j :=
  Graded.CDerOn.proof_noThen h

/-- (S13), for all the rules: a judgement is derivable if and only if it is derivable without
`then`. -/
theorem Graded.cDer_iff_noThen {j : Graded.CJudg T 𝓔} :
    Graded.CDer Sg 𝓔 Ax j ↔ Graded.CDerOn Sg 𝓔 Ax (fun _ c => c ≠ .thenReg ∧ c ≠ .thenLab) j :=
  Graded.proof_cDer_iff_noThen

variable {μ μ' : Mode} {l₀ l k : S.LTy} {L : LTyRD16 T.parts Γ l₀} {M : LTyRD16 T.parts Γ l}
  {t : CTm9BA T Γ ξ l₀ (.lab l)}

section On

variable {R' : Bool → CRuleD16 → Prop} (H : Graded.StoupRules Sg 𝓔 Ax R') (hsub : ∀ b c, R b c → R' b c)

include H hsub in
/-- Rules for (S4) that have those of `R` have the rules that (S13) puts for `then`. -/
theorem Graded.StoupRules.noThen_sub : ∀ b c, CRuleD16.NoThen R b c → R' b c :=
  Graded.StoupRules.proof_noThen_sub H hsub

variable (hR : ¬ R false .roInv)

include H hsub hR

/-- **(S4) Substitution for the stoup, with its conclusion in a set of rules**, in a region, with
(S13) first: the derivation of `r`, with the rules `R`, may use `then`, and does not use `ro-inv`;
`t` is typed with the rules `R'`, which have those of `R` and are rules for (S4), and so is
`r[t/k']`. -/
theorem Graded.CDerOn.ssubstOn_reg_of_noRoInv {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : Graded.CDerOn Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : Graded.CDerOn Sg 𝓔 Ax R' (.lab μ' L t M)) : Graded.CDerOn Sg 𝓔 Ax R' (.reg μ' L (r.ssubst t) P ε) :=
  hr.noThen.ssubstOn_reg H (H.noThen_sub hsub) (CRuleD16.NoThen.noRoInv hR) hμ ht

/-- **(S4) Substitution for the stoup, with its conclusion in a set of rules**, in a label term,
with (S13) first. -/
theorem Graded.CDerOn.ssubstOn_lab_of_noRoInv {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : Graded.CDerOn Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : Graded.CDerOn Sg 𝓔 Ax R' (.lab μ' L t M)) : Graded.CDerOn Sg 𝓔 Ax R' (.lab μ' L (s.ssubst t) K) :=
  hs.noThen.ssubstOn_lab H (H.noThen_sub hsub) (CRuleD16.NoThen.noRoInv hR) hμ ht

end On

variable (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax) (hR : ¬ R false .roInv)

include hlaw hR

/-- **(S4) Substitution for the stoup**, in a region, with (S13) first: the derivation of `r` may
use `then`, and does not use `ro-inv`. -/
theorem Graded.CDerOn.ssubst_reg_of_noRoInv {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : Graded.CDerOn Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : Graded.CDer Sg 𝓔 Ax (.lab μ' L t M)) : Graded.CDer Sg 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  hr.noThen.ssubst_reg hlaw (CRuleD16.NoThen.noRoInv hR) hμ ht

/-- **(S4) Substitution for the stoup**, in a label term, with (S13) first. -/
theorem Graded.CDerOn.ssubst_lab_of_noRoInv {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : Graded.CDerOn Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : Graded.CDer Sg 𝓔 Ax (.lab μ' L t M)) : Graded.CDer Sg 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  hs.noThen.ssubst_lab hlaw (CRuleD16.NoThen.noRoInv hR) hμ ht

/-- **(S4) Substitution for the stoup, for equations**, in a region, with (S13) first: from
`t = t' : M` and `r = r' : P`, with the typings of the four terms, those of `r` and `r'` without
`ro-inv`: `r[t/k'] = r'[t'/k'] : P`. -/
theorem Graded.CDerOn.ssubst_eqReg_of_noRoInv {b : Bool} {t' : CTm9BA T Γ ξ l₀ (.lab l)}
    {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (ht : Graded.CDer Sg 𝓔 Ax (.lab .part L t M)) (ht' : Graded.CDer Sg 𝓔 Ax (.lab .part L t' M))
    (hr : Graded.CDerOn Sg 𝓔 Ax R (.reg .part M r P ε)) (hr' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part M r' P ε'))
    (et : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M)) (er : Graded.CDer Sg 𝓔 Ax (.eqReg b M r r' P)) :
    Graded.CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  Graded.CDerOn.ssubst_eqReg hlaw (CRuleD16.NoThen.noRoInv hR) ht ht' hr.noThen hr'.noThen et er

/-- **(S4) Substitution for the stoup, for equations**, in a label term, with (S13) first. -/
theorem Graded.CDerOn.ssubst_eqLab_of_noRoInv {b : Bool} {t' : CTm9BA T Γ ξ l₀ (.lab l)}
    {s s' : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (ht : Graded.CDer Sg 𝓔 Ax (.lab .part L t M)) (ht' : Graded.CDer Sg 𝓔 Ax (.lab .part L t' M))
    (hs : Graded.CDerOn Sg 𝓔 Ax R (.lab .part M s K)) (hs' : Graded.CDerOn Sg 𝓔 Ax R (.lab .part M s' K))
    (et : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M)) (es : Graded.CDer Sg 𝓔 Ax (.eqLab b M s s' K)) :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  Graded.CDerOn.ssubst_eqLab hlaw (CRuleD16.NoThen.noRoInv hR) ht ht' hs.noThen hs'.noThen et es

end Statements

end Ref

end SSA
