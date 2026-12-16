module

public import Silmaril.SSA.KrishnaswamiDec16.Std.MetaAx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaThen.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.AxAgree.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Std.MetaAx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaAx.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ Δ : Ctx sigD16} {ξ : Comp Γ} {ζ : Comp Δ}

/-- The heap equations are closed under frame. -/
theorem ax_frameClosed9BA : CAx9BA.FrameClosed (ax9BA 𝔸) :=
  proof_ax_frameClosed9BA

/-- The heap equations are closed under substitution. -/
theorem ax_substClosed9BA : CAx9BA.SubstClosed (ax9BA 𝔸) :=
  proof_ax_substClosed9BA

variable {Sg : SpecsD16 (modelD16 𝔸)} {𝓔 : CEffAlg9BA (thrD16 𝔸)}

/-- **(S5), at the heap equations**: a judgement, of typing or of equality, is derivable if and
only if it is derivable without `frame`. -/
theorem cDer_iff_noFrame9BA {j : CJudg9BA (thrD16 𝔸) 𝓔} :
    CDer9BA Sg 𝓔 (ax9BA 𝔸) j ↔ CDerOn9BA Sg 𝓔 (ax9BA 𝔸)
      (fun _ c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  Ref.cDer_iff_noFrame'9BA ax_frameClosed9BA Heap.w1

/-- **(S3), at the heap equations**: a derivable judgement, of typing or of equality, is derivable
after a substitution. -/
theorem cDer_subst9BA {j : CJudg9BA (thrD16 𝔸) 𝓔} (h : CDer9BA Sg 𝓔 (ax9BA 𝔸) j) {Δ : Ctx sigD16}
    {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDer9BA Sg 𝓔 (ax9BA 𝔸) (j.subst σ) :=
  h.subst' ax_substClosed9BA σ

/-- **(S2), at the heap equations**: weakening. -/
theorem cDer_wk9BA {j : CJudg9BA (thrD16 𝔸) 𝓔} (h : CDer9BA Sg 𝓔 (ax9BA 𝔸) j) (A : sigD16.Ty) :
    CDer9BA Sg 𝓔 (ax9BA 𝔸) (j.wk A) :=
  h.wk' ax_substClosed9BA A

section Stoup

variable {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .roInv) {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l₀ l k : sigD16.LTy}
  {L : LTyRD16 (thrD16 𝔸).parts Γ l₀} {M : LTyRD16 (thrD16 𝔸).parts Γ l} {t : CTm9BA (thrD16 𝔸) Γ ξ l₀ (.lab l)}

include hR

/-- **(S4), at the heap equations**, for a region typed without `ro-inv`. -/
theorem ssubst_reg9BA {μ μ' : Mode} {r : CTm9BA (thrD16 𝔸) Γ ξ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn9BA Sg 𝓔 (ax9BA 𝔸) R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDer9BA Sg 𝓔 (ax9BA 𝔸) (.lab μ' L t M)) :
    CDer9BA Sg 𝓔 (ax9BA 𝔸) (.reg μ' L (r.ssubst t) P ε) :=
  hr.ssubst_reg_of_noRoInv (CLaw9BA.substClosed ax_substClosed9BA) hR hμ ht

/-- **(S4), at the heap equations**, for a label term typed without `ro-inv`. -/
theorem ssubst_lab9BA {μ μ' : Mode} {s : CTm9BA (thrD16 𝔸) Γ ξ l (.lab k)} {K : LTyRD16 (thrD16 𝔸).parts Γ k}
    (hs : CDerOn9BA Sg 𝓔 (ax9BA 𝔸) R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDer9BA Sg 𝓔 (ax9BA 𝔸) (.lab μ' L t M)) :
    CDer9BA Sg 𝓔 (ax9BA 𝔸) (.lab μ' L (s.ssubst t) K) :=
  hs.ssubst_lab_of_noRoInv (CLaw9BA.substClosed ax_substClosed9BA) hR hμ ht

/-- **(S4), at the heap equations, for equations**, in a region. -/
theorem ssubst_eqReg9BA {b : Bool} {t' : CTm9BA (thrD16 𝔸) Γ ξ l₀ (.lab l)} {r r' : CTm9BA (thrD16 𝔸) Γ ξ l .reg}
    {P : CAssnD16 (thrD16 𝔸) Γ} {ε ε' : 𝓔.E Γ} (ht : CDer9BA Sg 𝓔 (ax9BA 𝔸) (.lab .part L t M))
    (ht' : CDer9BA Sg 𝓔 (ax9BA 𝔸) (.lab .part L t' M))
    (hr : CDerOn9BA Sg 𝓔 (ax9BA 𝔸) R (.reg .part M r P ε))
    (hr' : CDerOn9BA Sg 𝓔 (ax9BA 𝔸) R (.reg .part M r' P ε'))
    (et : CDer9BA Sg 𝓔 (ax9BA 𝔸) (.eqLab b L t t' M)) (er : CDer9BA Sg 𝓔 (ax9BA 𝔸) (.eqReg b M r r' P)) :
    CDer9BA Sg 𝓔 (ax9BA 𝔸) (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOn9BA.ssubst_eqReg_of_noRoInv (CLaw9BA.substClosed ax_substClosed9BA) hR ht ht' hr hr' et er

/-- **(S4), at the heap equations, for equations**, in a label term. -/
theorem ssubst_eqLab9BA {b : Bool} {t' : CTm9BA (thrD16 𝔸) Γ ξ l₀ (.lab l)}
    {s s' : CTm9BA (thrD16 𝔸) Γ ξ l (.lab k)} {K : LTyRD16 (thrD16 𝔸).parts Γ k}
    (ht : CDer9BA Sg 𝓔 (ax9BA 𝔸) (.lab .part L t M)) (ht' : CDer9BA Sg 𝓔 (ax9BA 𝔸) (.lab .part L t' M))
    (hs : CDerOn9BA Sg 𝓔 (ax9BA 𝔸) R (.lab .part M s K))
    (hs' : CDerOn9BA Sg 𝓔 (ax9BA 𝔸) R (.lab .part M s' K))
    (et : CDer9BA Sg 𝓔 (ax9BA 𝔸) (.eqLab b L t t' M)) (es : CDer9BA Sg 𝓔 (ax9BA 𝔸) (.eqLab b M s s' K)) :
    CDer9BA Sg 𝓔 (ax9BA 𝔸) (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOn9BA.ssubst_eqLab_of_noRoInv (CLaw9BA.substClosed ax_substClosed9BA) hR ht ht' hs hs' et es

end Stoup

end Std

end SSA
