module

public import Silmaril.SSA.Krishnaswami.Conc.MetaThen.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaThen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaThen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

namespace LTyR

theorem seq_wk {A : S.Ty} (φ : Fx) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.seq φ).wk (A := A) = L.wk.seq φ :=
  @proof_seq_wk 𝔸 _ _ S W _ I Γ A φ

theorem lower_seq {O : S.Ty} (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (φ : Fx) : {k : S.LTy} →
    (M : LTyR I (O :: Γ) k) → (M.lower ρ hρ).seq φ = (M.seq φ).lower ρ hρ :=
  @proof_lower_seq 𝔸 _ _ S W _ I Γ O ρ hρ φ

theorem ex_seq {A : S.Ty} (φ : Fx) : {l : S.LTy} → (L : LTyR I (A :: Γ) l) →
    L.ex.seq φ = (L.seq φ).ex :=
  @proof_ex_seq 𝔸 _ _ S W _ I Γ A φ

/-- `(L · a) · b = L · (a · b)` -/
theorem seq_seq (a b : Fx) : {l : S.LTy} → (L : LTyR I Γ l) → (L.seq a).seq b = L.seq (a.both b) :=
  @proof_seq_seq 𝔸 _ _ S W _ I Γ a b

/-- `(L ⊓ M) · φ = (L · φ) ⊓ (M · φ)` -/
theorem meet_seq (φ : Fx) : {l : S.LTy} → (L M : LTyR I Γ l) →
    (L.meet M).seq φ = (L.seq φ).meet (M.seq φ) :=
  @proof_meet_seq 𝔸 _ _ S W _ I Γ φ

end LTyR

namespace SubD

/-- Subtyping under `· φ`. -/
theorem seq_mono (φ : Fx) : {l : S.LTy} → {L M : LTyR I Γ l} → SubD L M →
    SubD (L.seq φ) (M.seq φ) :=
  @proof_seq_mono 𝔸 _ _ S W _ I Γ φ

end SubD

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

/-- The first half of what (S13) says of a judgement. -/
theorem CJudg.ThenOK.der {R : CRule → Prop} {j : CJudg T 𝓔} (h : j.ThenOK Sg Ax R) :
    CDerOn Sg 𝓔 Ax R j :=
  CJudg.ThenOK.proof_der h

/-- `sub-effect` -/
local macro "se" : term => `((Or.inr (Or.inl rfl) : CRule.NoThen _ CRule.subEffectReg))

/-- (S13), in the form of the induction. -/
theorem CDerOn.thenOK {R : CRule → Prop} {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : j.ThenOK Sg Ax (CRule.NoThen R) :=
  CDerOn.proof_thenOK h

section Statements

variable {R : CRule → Prop}

/-- then, for a region, is admissible in the system without it. -/
theorem CDerOn.then_reg {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (δ : 𝓔.E Γ) :
    CDerOn Sg 𝓔 Ax (CRule.NoThen R) (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ)) :=
  h.thenOK.2 δ

/-- then, for a label term, is admissible in the system without it. -/
theorem CDerOn.then_lab {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M))
    (δ : 𝓔.E Γ) :
    CDerOn Sg 𝓔 Ax (CRule.NoThen R) (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ))) :=
  h.thenOK.2 δ

/-- **(S13) `then` is admissible.**  A judgement derivable with the rules `R`, of typing or of
equality, is derivable with the rules of `R` other than `then`, and `sub-effect`; where `R` has
`eq-effect`, and the rules `eff` of equations. -/
theorem CDerOn.noThen {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) :
    CDerOn Sg 𝓔 Ax (CRule.NoThen R) j :=
  CDerOn.proof_noThen h

/-- (S13), for all the rules: a judgement is derivable if and only if it is derivable without
`then`. -/
theorem cDer_iff_noThen {j : CJudg T 𝓔} :
    CDer Sg 𝓔 Ax j ↔ CDerOn Sg 𝓔 Ax (fun c => c ≠ .thenReg ∧ c ≠ .thenLab) j :=
  proof_cDer_iff_noThen

/-- The rules of a derivation without `then`, made from one without `ro-inv`, are those that (S4)
asks. -/
theorem CRule.NoThen.noRoInv (hR : ∀ c, R c → c ≠ .roInv) (c : CRule) (hc : CRule.NoThen R c) :
    c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv := by
  rcases hc with hc | rfl | ⟨_, rfl | rfl⟩
  · exact ⟨hc.2.1, hc.2.2, hR c hc.1⟩
  all_goals exact ⟨by decide, by decide, by decide⟩

variable (hlaw : CLaw.SubstClosed 𝓔 Ax) (hR : ∀ c, R c → c ≠ .roInv) {μ μ' : Mode}
  {l₀ l k : S.LTy} {L : LTyR T.parts Γ l₀} {M : LTyR T.parts Γ l} {t : CTm T Γ l₀ (.lab l)}

include hlaw hR

/-- **(S4) Substitution for the stoup**, in a region, with (S13) first: the derivation of `r` may
use `then`, and does not use `ro-inv`. -/
theorem CDerOn.ssubst_reg_of_noRoInv {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDer Sg 𝓔 Ax (.lab μ' L t M)) : CDer Sg 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  hr.noThen.ssubst_reg hlaw (CRule.NoThen.noRoInv hR) hμ ht

/-- **(S4) Substitution for the stoup**, in a label term, with (S13) first. -/
theorem CDerOn.ssubst_lab_of_noRoInv {s : CTm T Γ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDer Sg 𝓔 Ax (.lab μ' L t M)) : CDer Sg 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  hs.noThen.ssubst_lab hlaw (CRule.NoThen.noRoInv hR) hμ ht

/-- **(S4) Substitution for the stoup, for equations**, in a region, with (S13) first: from
`t = t' : M` and `r = r' : P`, with the typings of the four terms, those of `r` and `r'` without
`ro-inv`: `r[t/k'] = r'[t'/k'] : P`. -/
theorem CDerOn.ssubst_eqReg_of_noRoInv {b : Bool} {t' : CTm T Γ l₀ (.lab l)}
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (ht : CDer Sg 𝓔 Ax (.lab .part L t M)) (ht' : CDer Sg 𝓔 Ax (.lab .part L t' M))
    (hr : CDerOn Sg 𝓔 Ax R (.reg .part M r P ε)) (hr' : CDerOn Sg 𝓔 Ax R (.reg .part M r' P ε'))
    (et : CDer Sg 𝓔 Ax (.eqLab b L t t' M)) (er : CDer Sg 𝓔 Ax (.eqReg b M r r' P)) :
    CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOn.ssubst_eqReg hlaw (CRule.NoThen.noRoInv hR) ht ht' hr.noThen hr'.noThen et er

/-- **(S4) Substitution for the stoup, for equations**, in a label term, with (S13) first. -/
theorem CDerOn.ssubst_eqLab_of_noRoInv {b : Bool} {t' : CTm T Γ l₀ (.lab l)}
    {s s' : CTm T Γ l (.lab k)} {K : LTyR T.parts Γ k}
    (ht : CDer Sg 𝓔 Ax (.lab .part L t M)) (ht' : CDer Sg 𝓔 Ax (.lab .part L t' M))
    (hs : CDerOn Sg 𝓔 Ax R (.lab .part M s K)) (hs' : CDerOn Sg 𝓔 Ax R (.lab .part M s' K))
    (et : CDer Sg 𝓔 Ax (.eqLab b L t t' M)) (es : CDer Sg 𝓔 Ax (.eqLab b M s s' K)) :
    CDer Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOn.ssubst_eqLab hlaw (CRule.NoThen.noRoInv hR) ht ht' hs.noThen hs'.noThen et es

end Statements

end Ref

end SSA
