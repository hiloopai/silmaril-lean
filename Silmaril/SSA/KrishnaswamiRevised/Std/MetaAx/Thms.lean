module

public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaAx.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ Δ : Ctx sig}

variable {Sg : Specs (model 𝔸)} {𝓔 : CEffAlgRev (thr 𝔸)}

/-- **(S5), at the heap equations**: a judgement, of typing or of equality, is derivable if and
only if it is derivable without `frame`. -/
theorem cDer_iff_noFrameRev {j : CJudgRev (thr 𝔸) 𝓔} :
    CDerRev Sg 𝓔 (ax 𝔸) j ↔ CDerOnRev Sg 𝓔 (ax 𝔸)
      (fun c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  Ref.cDer_iff_noFrame'Rev ax_frameClosed

/-- **(S3), at the heap equations**: a derivable judgement, of typing or of equality, is derivable
after a substitution. -/
theorem cDer_substRev {j : CJudgRev (thr 𝔸) 𝓔} (h : CDerRev Sg 𝓔 (ax 𝔸) j) {Δ : Ctx sig}
    (σ : Subst j.ctx Δ) : CDerRev Sg 𝓔 (ax 𝔸) (j.subst σ) :=
  h.subst' ax_substClosed σ

/-- **(S2), at the heap equations**: weakening. -/
theorem cDer_wkRev {j : CJudgRev (thr 𝔸) 𝓔} (h : CDerRev Sg 𝓔 (ax 𝔸) j) (A : sig.Ty) :
    CDerRev Sg 𝓔 (ax 𝔸) (j.wk A) :=
  h.wk' ax_substClosed A

section Stoup

variable {R : CRuleRev → Prop} (hR : ∀ c, R c → c ≠ .roInv) {Γ : Ctx sig} {l₀ l k : sig.LTy}
  {L : LTyR (thr 𝔸).parts Γ l₀} {M : LTyR (thr 𝔸).parts Γ l} {t : CTm (thr 𝔸) Γ l₀ (.lab l)}

include hR

/-- **(S4), at the heap equations**, for a region typed without `ro-inv`. -/
theorem ssubst_regRev {μ μ' : Mode} {r : CTm (thr 𝔸) Γ l .reg} {P : CAssn (thr 𝔸) Γ} {ε : 𝓔.E Γ}
    (hr : CDerOnRev Sg 𝓔 (ax 𝔸) R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDerRev Sg 𝓔 (ax 𝔸) (.lab μ' L t M)) :
    CDerRev Sg 𝓔 (ax 𝔸) (.reg μ' L (r.ssubst t) P ε) :=
  hr.ssubst_reg_of_noRoInv (CLawRev.substClosed ax_substClosed) hR hμ ht

/-- **(S4), at the heap equations**, for a label term typed without `ro-inv`. -/
theorem ssubst_labRev {μ μ' : Mode} {s : CTm (thr 𝔸) Γ l (.lab k)} {K : LTyR (thr 𝔸).parts Γ k}
    (hs : CDerOnRev Sg 𝓔 (ax 𝔸) R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDerRev Sg 𝓔 (ax 𝔸) (.lab μ' L t M)) :
    CDerRev Sg 𝓔 (ax 𝔸) (.lab μ' L (s.ssubst t) K) :=
  hs.ssubst_lab_of_noRoInv (CLawRev.substClosed ax_substClosed) hR hμ ht

/-- **(S4), at the heap equations, for equations**, in a region. -/
theorem ssubst_eqRegRev {b : Bool} {t' : CTm (thr 𝔸) Γ l₀ (.lab l)} {r r' : CTm (thr 𝔸) Γ l .reg}
    {P : CAssn (thr 𝔸) Γ} {ε ε' : 𝓔.E Γ} (ht : CDerRev Sg 𝓔 (ax 𝔸) (.lab .part L t M))
    (ht' : CDerRev Sg 𝓔 (ax 𝔸) (.lab .part L t' M))
    (hr : CDerOnRev Sg 𝓔 (ax 𝔸) R (.reg .part M r P ε))
    (hr' : CDerOnRev Sg 𝓔 (ax 𝔸) R (.reg .part M r' P ε'))
    (et : CDerRev Sg 𝓔 (ax 𝔸) (.eqLab b L t t' M)) (er : CDerRev Sg 𝓔 (ax 𝔸) (.eqReg b M r r' P)) :
    CDerRev Sg 𝓔 (ax 𝔸) (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOnRev.ssubst_eqReg_of_noRoInv (CLawRev.substClosed ax_substClosed) hR ht ht' hr hr' et er

/-- **(S4), at the heap equations, for equations**, in a label term. -/
theorem ssubst_eqLabRev {b : Bool} {t' : CTm (thr 𝔸) Γ l₀ (.lab l)}
    {s s' : CTm (thr 𝔸) Γ l (.lab k)} {K : LTyR (thr 𝔸).parts Γ k}
    (ht : CDerRev Sg 𝓔 (ax 𝔸) (.lab .part L t M)) (ht' : CDerRev Sg 𝓔 (ax 𝔸) (.lab .part L t' M))
    (hs : CDerOnRev Sg 𝓔 (ax 𝔸) R (.lab .part M s K))
    (hs' : CDerOnRev Sg 𝓔 (ax 𝔸) R (.lab .part M s' K))
    (et : CDerRev Sg 𝓔 (ax 𝔸) (.eqLab b L t t' M)) (es : CDerRev Sg 𝓔 (ax 𝔸) (.eqLab b M s s' K)) :
    CDerRev Sg 𝓔 (ax 𝔸) (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOnRev.ssubst_eqLab_of_noRoInv (CLawRev.substClosed ax_substClosed) hR ht ht' hs hs' et es

end Stoup

end Std

end SSA
