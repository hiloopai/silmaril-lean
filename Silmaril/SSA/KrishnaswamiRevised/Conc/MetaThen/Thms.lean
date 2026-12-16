module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaThen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaThen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaThen.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

namespace SubDRev

/-- Subtyping under `· φ`. -/
theorem seq_mono (φ : Fx) : {l : S.LTy} → {L M : LTyR I Γ l} → SubDRev L M →
    SubDRev (L.seq φ) (M.seq φ) :=
  @proof_seq_mono 𝔸 _ _ S W _ I Γ φ

end SubDRev

variable {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

/-- The first half of what (S13) says of a judgement. -/
theorem CJudgRev.ThenOK.der {R : CRuleRev → Prop} {j : CJudgRev T 𝓔} (h : j.ThenOK Sg Ax R) :
    CDerOnRev Sg 𝓔 Ax R j :=
  CJudgRev.ThenOK.proof_der h

/-- (S13), in the form of the induction. -/
theorem CDerOnRev.thenOK {R : CRuleRev → Prop} {j : CJudgRev T 𝓔}
    (h : CDerOnRev Sg 𝓔 Ax R j) : j.ThenOK Sg Ax (CRuleRev.NoThen R) :=
  CDerOnRev.proof_thenOK h

section Statements

variable {R : CRuleRev → Prop}

/-- then, for a region, is admissible in the system without it. -/
theorem CDerOnRev.then_reg {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L r P ε)) (δ : 𝓔.E Γ) :
    CDerOnRev Sg 𝓔 Ax (CRuleRev.NoThen R) (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ)) :=
  h.thenOK.2 δ

/-- then, for a label term, is admissible in the system without it. -/
theorem CDerOnRev.then_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerOnRev Sg 𝓔 Ax R (.lab μ L t M))
    (δ : 𝓔.E Γ) :
    CDerOnRev Sg 𝓔 Ax (CRuleRev.NoThen R) (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ))) :=
  h.thenOK.2 δ

/-- **(S13) `then` is admissible.**  A judgement derivable with the rules `R`, of typing or of
equality, is derivable with the rules of `R` other than `then`, and `sub-effect`; where `R` has
`eq-effect`, and the rules `eff` of equations. -/
theorem CDerOnRev.noThen {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) :
    CDerOnRev Sg 𝓔 Ax (CRuleRev.NoThen R) j :=
  CDerOnRev.proof_noThen h

/-- (S13), for all the rules: a judgement is derivable if and only if it is derivable without
`then`. -/
theorem cDer_iff_noThenRev {j : CJudgRev T 𝓔} :
    CDerRev Sg 𝓔 Ax j ↔ CDerOnRev Sg 𝓔 Ax (fun c => c ≠ .thenReg ∧ c ≠ .thenLab) j :=
  proof_cDer_iff_noThenRev

/-- The rules of a derivation without `then`, made from one without `ro-inv`, are those that (S4)
asks. -/
theorem CRuleRev.NoThen.noRoInv (hR : ∀ c, R c → c ≠ .roInv) (c : CRuleRev) (hc : CRuleRev.NoThen R c) :
    c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv := by
  rcases hc with hc | rfl | ⟨_, rfl | rfl⟩
  · exact ⟨hc.2.1, hc.2.2, hR c hc.1⟩
  all_goals exact ⟨by decide, by decide, by decide⟩

variable (hlaw : CLawRev.SubstClosed 𝓔 Ax) (hR : ∀ c, R c → c ≠ .roInv) {μ μ' : Mode}
  {l₀ l k : S.LTy} {L : LTyR T.parts Γ l₀} {M : LTyR T.parts Γ l} {t : CTm T Γ l₀ (.lab l)}

include hlaw hR

/-- **(S4) Substitution for the stoup**, in a region, with (S13) first: the derivation of `r` may
use `then`, and does not use `ro-inv`. -/
theorem CDerOnRev.ssubst_reg_of_noRoInv {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOnRev Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDerRev Sg 𝓔 Ax (.lab μ' L t M)) : CDerRev Sg 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  hr.noThen.ssubst_reg hlaw (CRuleRev.NoThen.noRoInv hR) hμ ht

/-- **(S4) Substitution for the stoup**, in a label term, with (S13) first. -/
theorem CDerOnRev.ssubst_lab_of_noRoInv {s : CTm T Γ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOnRev Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDerRev Sg 𝓔 Ax (.lab μ' L t M)) : CDerRev Sg 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  hs.noThen.ssubst_lab hlaw (CRuleRev.NoThen.noRoInv hR) hμ ht

/-- **(S4) Substitution for the stoup, for equations**, in a region, with (S13) first: from
`t = t' : M` and `r = r' : P`, with the typings of the four terms, those of `r` and `r'` without
`ro-inv`: `r[t/k'] = r'[t'/k'] : P`. -/
theorem CDerOnRev.ssubst_eqReg_of_noRoInv {b : Bool} {t' : CTm T Γ l₀ (.lab l)}
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (ht : CDerRev Sg 𝓔 Ax (.lab .part L t M)) (ht' : CDerRev Sg 𝓔 Ax (.lab .part L t' M))
    (hr : CDerOnRev Sg 𝓔 Ax R (.reg .part M r P ε)) (hr' : CDerOnRev Sg 𝓔 Ax R (.reg .part M r' P ε'))
    (et : CDerRev Sg 𝓔 Ax (.eqLab b L t t' M)) (er : CDerRev Sg 𝓔 Ax (.eqReg b M r r' P)) :
    CDerRev Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOnRev.ssubst_eqReg hlaw (CRuleRev.NoThen.noRoInv hR) ht ht' hr.noThen hr'.noThen et er

/-- **(S4) Substitution for the stoup, for equations**, in a label term, with (S13) first. -/
theorem CDerOnRev.ssubst_eqLab_of_noRoInv {b : Bool} {t' : CTm T Γ l₀ (.lab l)}
    {s s' : CTm T Γ l (.lab k)} {K : LTyR T.parts Γ k}
    (ht : CDerRev Sg 𝓔 Ax (.lab .part L t M)) (ht' : CDerRev Sg 𝓔 Ax (.lab .part L t' M))
    (hs : CDerOnRev Sg 𝓔 Ax R (.lab .part M s K)) (hs' : CDerOnRev Sg 𝓔 Ax R (.lab .part M s' K))
    (et : CDerRev Sg 𝓔 Ax (.eqLab b L t t' M)) (es : CDerRev Sg 𝓔 Ax (.eqLab b M s s' K)) :
    CDerRev Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOnRev.ssubst_eqLab hlaw (CRuleRev.NoThen.noRoInv hR) ht ht' hs.noThen hs'.noThen et es

end Statements

end Ref

end SSA
