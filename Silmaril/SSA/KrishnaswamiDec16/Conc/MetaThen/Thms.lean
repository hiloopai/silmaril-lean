module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaThen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaThen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaThen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

namespace LTyRD16

theorem seq_wk {A : S.Ty} (φ : Fx) : {l : S.LTy} → (L : LTyRD16 I Γ l) →
    (L.seq φ).wk (A := A) = L.wk.seq φ :=
  @proof_seq_wk 𝔸 _ _ S W _ I Γ A φ

theorem lower_seq {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (φ : Fx) : {k : S.LTy} →
    (M : LTyRD16 I (O :: Γ) k) → (M.lower ρ hρ).seq φ = (M.seq φ).lower ρ hρ :=
  @proof_lower_seq 𝔸 _ _ S W _ I Γ O ρ hρ φ

theorem ex_seq {A : S.Ty} (φ : Fx) : {l : S.LTy} → (L : LTyRD16 I (A :: Γ) l) →
    L.ex.seq φ = (L.seq φ).ex :=
  @proof_ex_seq 𝔸 _ _ S W _ I Γ A φ

/-- `(L · a) · b = L · (a · b)` -/
theorem seq_seq (a b : Fx) : {l : S.LTy} → (L : LTyRD16 I Γ l) → (L.seq a).seq b = L.seq (a.both b) :=
  @proof_seq_seq 𝔸 _ _ S W _ I Γ a b

/-- `(L ⊓ M) · φ = (L · φ) ⊓ (M · φ)` -/
theorem meet_seq (φ : Fx) : {l : S.LTy} → (L M : LTyRD16 I Γ l) →
    (L.meet M).seq φ = (L.seq φ).meet (M.seq φ) :=
  @proof_meet_seq 𝔸 _ _ S W _ I Γ φ

end LTyRD16

namespace SubDD16

/-- Subtyping under `· φ`. -/
theorem seq_mono (φ : Fx) : {l : S.LTy} → {L M : LTyRD16 I Γ l} → SubDD16 L M →
    SubDD16 (L.seq φ) (M.seq φ) :=
  @proof_seq_mono 𝔸 _ _ S W _ I Γ φ

end SubDD16

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- The first half of what (S13) says of a judgement. -/
theorem CJudgD16.ThenOK.der {R : Bool → CRuleD16 → Prop} {j : CJudgD16 T 𝓔} (h : j.ThenOK Sg Ax R) :
    CDerOnD16 Sg 𝓔 Ax R j :=
  CJudgD16.ThenOK.proof_der h

/-- `sub-effect` -/
local macro "se" : term => `((Or.inr (Or.inl ⟨rfl, rfl⟩) : CRuleD16.NoThen _ false CRuleD16.subEffectReg))

/-- (S13), in the form of the induction. -/
theorem CDerOnD16.thenOK {R : Bool → CRuleD16 → Prop} {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) : j.ThenOK Sg Ax (CRuleD16.NoThen R) :=
  CDerOnD16.proof_thenOK h

section Statements

variable {R : Bool → CRuleD16 → Prop}

/-- then, for a region, is admissible in the system without it. -/
theorem CDerOnD16.then_reg {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε)) (δ : 𝓔.E Γ) :
    CDerOnD16 Sg 𝓔 Ax (CRuleD16.NoThen R) (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ)) :=
  h.thenOK.2 δ

/-- then, for a label term, is admissible in the system without it. -/
theorem CDerOnD16.then_lab {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k} (h : CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M))
    (δ : 𝓔.E Γ) :
    CDerOnD16 Sg 𝓔 Ax (CRuleD16.NoThen R) (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ))) :=
  h.thenOK.2 δ

/-- **(S13) `then` is admissible.**  A judgement derivable with the rules `R`, of typing or of
equality, is derivable with the rules of `R` other than `then`, and `sub-effect`; where `R` has
`eq-effect`, and the rules `eff` of equations. -/
theorem CDerOnD16.noThen {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) :
    CDerOnD16 Sg 𝓔 Ax (CRuleD16.NoThen R) j :=
  CDerOnD16.proof_noThen h

/-- (S13), for all the rules: a judgement is derivable if and only if it is derivable without
`then`. -/
theorem cDer_iff_noThenD16 {j : CJudgD16 T 𝓔} :
    CDerD16 Sg 𝓔 Ax j ↔ CDerOnD16 Sg 𝓔 Ax (fun _ c => c ≠ .thenReg ∧ c ≠ .thenLab) j :=
  proof_cDer_iff_noThenD16

/-- The rules of a derivation without `then`, made from one without `ro-inv`, are those that (S4)
asks. -/
theorem CRuleD16.NoThen.noRoInv (hR : ¬ R false .roInv) (c : CRuleD16)
    (hc : CRuleD16.NoThen R false c) : c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv := by
  rcases hc with hc | ⟨_, rfl⟩ | ⟨_, _, rfl | rfl⟩
  · exact ⟨hc.2.1, hc.2.2, fun e => hR (e ▸ hc.1)⟩
  all_goals exact ⟨by decide, by decide, by decide⟩

variable {μ μ' : Mode} {l₀ l k : S.LTy} {L : LTyRD16 T.parts Γ l₀} {M : LTyRD16 T.parts Γ l}
  {t : CTmD16 T Γ l₀ (.lab l)}

section On

variable {R' : Bool → CRuleD16 → Prop} (H : StoupRules Sg 𝓔 Ax R') (hsub : ∀ b c, R b c → R' b c)

include H hsub in
/-- Rules for (S4) that have those of `R` have the rules that (S13) puts for `then`. -/
theorem StoupRules.noThen_sub : ∀ b c, CRuleD16.NoThen R b c → R' b c :=
  StoupRules.proof_noThen_sub H hsub

variable (hR : ¬ R false .roInv)

include H hsub hR

/-- **(S4) Substitution for the stoup, with its conclusion in a set of rules**, in a region, with
(S13) first: the derivation of `r`, with the rules `R`, may use `then`, and does not use `ro-inv`;
`t` is typed with the rules `R'`, which have those of `R` and are rules for (S4), and so is
`r[t/k']`. -/
theorem CDerOnD16.ssubstOn_reg_of_noRoInv {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOnD16 Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDerOnD16 Sg 𝓔 Ax R' (.lab μ' L t M)) : CDerOnD16 Sg 𝓔 Ax R' (.reg μ' L (r.ssubst t) P ε) :=
  hr.noThen.ssubstOn_reg H (H.noThen_sub hsub) (CRuleD16.NoThen.noRoInv hR) hμ ht

/-- **(S4) Substitution for the stoup, with its conclusion in a set of rules**, in a label term,
with (S13) first. -/
theorem CDerOnD16.ssubstOn_lab_of_noRoInv {s : CTmD16 T Γ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : CDerOnD16 Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDerOnD16 Sg 𝓔 Ax R' (.lab μ' L t M)) : CDerOnD16 Sg 𝓔 Ax R' (.lab μ' L (s.ssubst t) K) :=
  hs.noThen.ssubstOn_lab H (H.noThen_sub hsub) (CRuleD16.NoThen.noRoInv hR) hμ ht

end On

variable (hlaw : CLawD16.SubstClosed 𝓔 Ax) (hR : ¬ R false .roInv)

include hlaw hR

/-- **(S4) Substitution for the stoup**, in a region, with (S13) first: the derivation of `r` may
use `then`, and does not use `ro-inv`. -/
theorem CDerOnD16.ssubst_reg_of_noRoInv {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOnD16 Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDerD16 Sg 𝓔 Ax (.lab μ' L t M)) : CDerD16 Sg 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  hr.noThen.ssubst_reg hlaw (CRuleD16.NoThen.noRoInv hR) hμ ht

/-- **(S4) Substitution for the stoup**, in a label term, with (S13) first. -/
theorem CDerOnD16.ssubst_lab_of_noRoInv {s : CTmD16 T Γ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : CDerOnD16 Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDerD16 Sg 𝓔 Ax (.lab μ' L t M)) : CDerD16 Sg 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  hs.noThen.ssubst_lab hlaw (CRuleD16.NoThen.noRoInv hR) hμ ht

/-- **(S4) Substitution for the stoup, for equations**, in a region, with (S13) first: from
`t = t' : M` and `r = r' : P`, with the typings of the four terms, those of `r` and `r'` without
`ro-inv`: `r[t/k'] = r'[t'/k'] : P`. -/
theorem CDerOnD16.ssubst_eqReg_of_noRoInv {b : Bool} {t' : CTmD16 T Γ l₀ (.lab l)}
    {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (ht : CDerD16 Sg 𝓔 Ax (.lab .part L t M)) (ht' : CDerD16 Sg 𝓔 Ax (.lab .part L t' M))
    (hr : CDerOnD16 Sg 𝓔 Ax R (.reg .part M r P ε)) (hr' : CDerOnD16 Sg 𝓔 Ax R (.reg .part M r' P ε'))
    (et : CDerD16 Sg 𝓔 Ax (.eqLab b L t t' M)) (er : CDerD16 Sg 𝓔 Ax (.eqReg b M r r' P)) :
    CDerD16 Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOnD16.ssubst_eqReg hlaw (CRuleD16.NoThen.noRoInv hR) ht ht' hr.noThen hr'.noThen et er

/-- **(S4) Substitution for the stoup, for equations**, in a label term, with (S13) first. -/
theorem CDerOnD16.ssubst_eqLab_of_noRoInv {b : Bool} {t' : CTmD16 T Γ l₀ (.lab l)}
    {s s' : CTmD16 T Γ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (ht : CDerD16 Sg 𝓔 Ax (.lab .part L t M)) (ht' : CDerD16 Sg 𝓔 Ax (.lab .part L t' M))
    (hs : CDerOnD16 Sg 𝓔 Ax R (.lab .part M s K)) (hs' : CDerOnD16 Sg 𝓔 Ax R (.lab .part M s' K))
    (et : CDerD16 Sg 𝓔 Ax (.eqLab b L t t' M)) (es : CDerD16 Sg 𝓔 Ax (.eqLab b M s s' K)) :
    CDerD16 Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOnD16.ssubst_eqLab hlaw (CRuleD16.NoThen.noRoInv hR) ht ht' hs.noThen hs'.noThen et es

end Statements

end Ref

end SSA
