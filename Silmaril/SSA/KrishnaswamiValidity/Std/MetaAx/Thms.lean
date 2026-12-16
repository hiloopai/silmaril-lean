module

public import Silmaril.SSA.Krishnaswami9BA.Std.MetaAx.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.Eff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/MetaAx.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ Δ : Ctx sigD16} {ξ : Comp Γ} {ζ : Comp Δ}

variable {Sg : SpecsD16 (modelD16 𝔸)} {𝓔 : Graded.CEffAlg (thrD16 𝔸)}

/-- **(S5), at the heap equations**: a judgement, of typing or of equality, is derivable if and
only if it is derivable without `frame`. -/
theorem Graded.cDer_iff_noFrame {j : Graded.CJudg (thrD16 𝔸) 𝓔} :
    Graded.CDer Sg 𝓔 (ax9BA 𝔸) j ↔ Graded.CDerOn Sg 𝓔 (ax9BA 𝔸)
      (fun _ c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  Ref.Graded.cDer_iff_noFrame' ax_frameClosed9BA Heap.w1

/-- **(S3), at the heap equations**: a derivable judgement, of typing or of equality, is derivable
after a substitution. -/
theorem Graded.cDer_subst {j : Graded.CJudg (thrD16 𝔸) 𝓔} (h : Graded.CDer Sg 𝓔 (ax9BA 𝔸) j) {Δ : Ctx sigD16}
    {ζ : Comp Δ} (σ : MSubst j.mark ζ) : Graded.CDer Sg 𝓔 (ax9BA 𝔸) (j.subst σ) :=
  h.subst' ax_substClosed9BA σ

/-- **(S2), at the heap equations**: weakening. -/
theorem Graded.cDer_wk {j : Graded.CJudg (thrD16 𝔸) 𝓔} (h : Graded.CDer Sg 𝓔 (ax9BA 𝔸) j) (A : sigD16.Ty) :
    Graded.CDer Sg 𝓔 (ax9BA 𝔸) (j.wk A) :=
  h.wk' ax_substClosed9BA A

section Stoup

variable {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .roInv) {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l₀ l k : sigD16.LTy}
  {L : LTyRD16 (thrD16 𝔸).parts Γ l₀} {M : LTyRD16 (thrD16 𝔸).parts Γ l} {t : CTm9BA (thrD16 𝔸) Γ ξ l₀ (.lab l)}

include hR

/-- **(S4), at the heap equations**, for a region typed without `ro-inv`. -/
theorem Graded.ssubst_reg {μ μ' : Mode} {r : CTm9BA (thrD16 𝔸) Γ ξ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ} {ε : 𝓔.E Γ}
    (hr : Graded.CDerOn Sg 𝓔 (ax9BA 𝔸) R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : Graded.CDer Sg 𝓔 (ax9BA 𝔸) (.lab μ' L t M)) :
    Graded.CDer Sg 𝓔 (ax9BA 𝔸) (.reg μ' L (r.ssubst t) P ε) :=
  hr.ssubst_reg_of_noRoInv (Graded.CLaw.substClosed ax_substClosed9BA) hR hμ ht

/-- **(S4), at the heap equations**, for a label term typed without `ro-inv`. -/
theorem Graded.ssubst_lab {μ μ' : Mode} {s : CTm9BA (thrD16 𝔸) Γ ξ l (.lab k)} {K : LTyRD16 (thrD16 𝔸).parts Γ k}
    (hs : Graded.CDerOn Sg 𝓔 (ax9BA 𝔸) R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : Graded.CDer Sg 𝓔 (ax9BA 𝔸) (.lab μ' L t M)) :
    Graded.CDer Sg 𝓔 (ax9BA 𝔸) (.lab μ' L (s.ssubst t) K) :=
  hs.ssubst_lab_of_noRoInv (Graded.CLaw.substClosed ax_substClosed9BA) hR hμ ht

/-- **(S4), at the heap equations, for equations**, in a region. -/
theorem Graded.ssubst_eqReg {b : Bool} {t' : CTm9BA (thrD16 𝔸) Γ ξ l₀ (.lab l)} {r r' : CTm9BA (thrD16 𝔸) Γ ξ l .reg}
    {P : CAssnD16 (thrD16 𝔸) Γ} {ε ε' : 𝓔.E Γ} (ht : Graded.CDer Sg 𝓔 (ax9BA 𝔸) (.lab .part L t M))
    (ht' : Graded.CDer Sg 𝓔 (ax9BA 𝔸) (.lab .part L t' M))
    (hr : Graded.CDerOn Sg 𝓔 (ax9BA 𝔸) R (.reg .part M r P ε))
    (hr' : Graded.CDerOn Sg 𝓔 (ax9BA 𝔸) R (.reg .part M r' P ε'))
    (et : Graded.CDer Sg 𝓔 (ax9BA 𝔸) (.eqLab b L t t' M)) (er : Graded.CDer Sg 𝓔 (ax9BA 𝔸) (.eqReg b M r r' P)) :
    Graded.CDer Sg 𝓔 (ax9BA 𝔸) (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  Graded.CDerOn.ssubst_eqReg_of_noRoInv (Graded.CLaw.substClosed ax_substClosed9BA) hR ht ht' hr hr' et er

/-- **(S4), at the heap equations, for equations**, in a label term. -/
theorem Graded.ssubst_eqLab {b : Bool} {t' : CTm9BA (thrD16 𝔸) Γ ξ l₀ (.lab l)}
    {s s' : CTm9BA (thrD16 𝔸) Γ ξ l (.lab k)} {K : LTyRD16 (thrD16 𝔸).parts Γ k}
    (ht : Graded.CDer Sg 𝓔 (ax9BA 𝔸) (.lab .part L t M)) (ht' : Graded.CDer Sg 𝓔 (ax9BA 𝔸) (.lab .part L t' M))
    (hs : Graded.CDerOn Sg 𝓔 (ax9BA 𝔸) R (.lab .part M s K))
    (hs' : Graded.CDerOn Sg 𝓔 (ax9BA 𝔸) R (.lab .part M s' K))
    (et : Graded.CDer Sg 𝓔 (ax9BA 𝔸) (.eqLab b L t t' M)) (es : Graded.CDer Sg 𝓔 (ax9BA 𝔸) (.eqLab b M s s' K)) :
    Graded.CDer Sg 𝓔 (ax9BA 𝔸) (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  Graded.CDerOn.ssubst_eqLab_of_noRoInv (Graded.CLaw.substClosed ax_substClosed9BA) hR ht ht' hs hs' et es

end Stoup

end Std

end SSA
