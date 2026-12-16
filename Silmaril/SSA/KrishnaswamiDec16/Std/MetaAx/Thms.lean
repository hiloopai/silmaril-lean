module

public import Silmaril.SSA.KrishnaswamiRevised.Std.MetaAx.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.AxAgree.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Std.MetaAx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaAx.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ Δ : Ctx sigD16}

theorem pt_substSD16 (l : Tm sigD16 .pure Γ (.base .loc)) (w : Tm sigD16 .pure Γ (.base .val))
    (σ : Subst Γ Δ) : (ptD16 (𝔸 := 𝔸) l w).substS σ = ptD16 (l.subst σ) (w.subst σ) :=
  proof_pt_substSD16 l w σ

theorem ptAny_substSD16 (l : Tm sigD16 .pure Γ (.base .loc)) (σ : Subst Γ Δ) :
    (ptAnyD16 (𝔸 := 𝔸) l).substS σ = ptAnyD16 (l.subst σ) :=
  proof_ptAny_substSD16 l σ

theorem tm_subst_pairD16 {A B : sigD16.Ty} (v : Tm sigD16 .pure Γ A) (w : Tm sigD16 .pure Γ B)
    (σ : Subst Γ Δ) : (Tm.pair v w).subst σ = .pair (v.subst σ) (w.subst σ) :=
  proof_tm_subst_pairD16 v w σ

/-- An entailment of `X ∗ ⊤`, after a substitution. -/
theorem entails_substS_star_topD16 {P : CAssnD16 (thrD16 𝔸) Γ} {X : Ref.AssnD16 (modelD16 𝔸) Γ}
    {X' : Ref.AssnD16 (modelD16 𝔸) Δ} (σ : Subst Γ Δ) (e : X.substS σ = X')
    (h : P.Entails ((liftAD16 (thrD16 𝔸) X).star .top)) :
    (P.substS σ).Entails ((liftAD16 (thrD16 𝔸) X').star .top) :=
  proof_entails_substS_star_topD16 σ e h

/-- The heap equations are closed under frame. -/
theorem ax_frameClosedD16 : CAxD16.FrameClosed (axD16 𝔸) :=
  proof_ax_frameClosedD16

/-- The heap equations are closed under substitution. -/
theorem ax_substClosedD16 : CAxD16.SubstClosed (axD16 𝔸) :=
  proof_ax_substClosedD16

variable {Sg : SpecsD16 (modelD16 𝔸)} {𝓔 : CEffAlgD16 (thrD16 𝔸)}

/-- **(S5), at the heap equations**: a judgement, of typing or of equality, is derivable if and
only if it is derivable without `frame`. -/
theorem cDer_iff_noFrameD16 {j : CJudgD16 (thrD16 𝔸) 𝓔} :
    CDerD16 Sg 𝓔 (axD16 𝔸) j ↔ CDerOnD16 Sg 𝓔 (axD16 𝔸)
      (fun _ c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  Ref.cDer_iff_noFrame'D16 ax_frameClosedD16 Heap.w1

/-- **(S3), at the heap equations**: a derivable judgement, of typing or of equality, is derivable
after a substitution. -/
theorem cDer_substD16 {j : CJudgD16 (thrD16 𝔸) 𝓔} (h : CDerD16 Sg 𝓔 (axD16 𝔸) j) {Δ : Ctx sigD16}
    (σ : Subst j.ctx Δ) : CDerD16 Sg 𝓔 (axD16 𝔸) (j.subst σ) :=
  h.subst' ax_substClosedD16 σ

/-- **(S2), at the heap equations**: weakening. -/
theorem cDer_wkD16 {j : CJudgD16 (thrD16 𝔸) 𝓔} (h : CDerD16 Sg 𝓔 (axD16 𝔸) j) (A : sigD16.Ty) :
    CDerD16 Sg 𝓔 (axD16 𝔸) (j.wk A) :=
  h.wk' ax_substClosedD16 A

section Stoup

variable {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .roInv) {Γ : Ctx sigD16} {l₀ l k : sigD16.LTy}
  {L : LTyRD16 (thrD16 𝔸).parts Γ l₀} {M : LTyRD16 (thrD16 𝔸).parts Γ l} {t : CTmD16 (thrD16 𝔸) Γ l₀ (.lab l)}

include hR

/-- **(S4), at the heap equations**, for a region typed without `ro-inv`. -/
theorem ssubst_regD16 {μ μ' : Mode} {r : CTmD16 (thrD16 𝔸) Γ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ} {ε : 𝓔.E Γ}
    (hr : CDerOnD16 Sg 𝓔 (axD16 𝔸) R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDerD16 Sg 𝓔 (axD16 𝔸) (.lab μ' L t M)) :
    CDerD16 Sg 𝓔 (axD16 𝔸) (.reg μ' L (r.ssubst t) P ε) :=
  hr.ssubst_reg_of_noRoInv (CLawD16.substClosed ax_substClosedD16) hR hμ ht

/-- **(S4), at the heap equations**, for a label term typed without `ro-inv`. -/
theorem ssubst_labD16 {μ μ' : Mode} {s : CTmD16 (thrD16 𝔸) Γ l (.lab k)} {K : LTyRD16 (thrD16 𝔸).parts Γ k}
    (hs : CDerOnD16 Sg 𝓔 (axD16 𝔸) R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDerD16 Sg 𝓔 (axD16 𝔸) (.lab μ' L t M)) :
    CDerD16 Sg 𝓔 (axD16 𝔸) (.lab μ' L (s.ssubst t) K) :=
  hs.ssubst_lab_of_noRoInv (CLawD16.substClosed ax_substClosedD16) hR hμ ht

/-- **(S4), at the heap equations, for equations**, in a region. -/
theorem ssubst_eqRegD16 {b : Bool} {t' : CTmD16 (thrD16 𝔸) Γ l₀ (.lab l)} {r r' : CTmD16 (thrD16 𝔸) Γ l .reg}
    {P : CAssnD16 (thrD16 𝔸) Γ} {ε ε' : 𝓔.E Γ} (ht : CDerD16 Sg 𝓔 (axD16 𝔸) (.lab .part L t M))
    (ht' : CDerD16 Sg 𝓔 (axD16 𝔸) (.lab .part L t' M))
    (hr : CDerOnD16 Sg 𝓔 (axD16 𝔸) R (.reg .part M r P ε))
    (hr' : CDerOnD16 Sg 𝓔 (axD16 𝔸) R (.reg .part M r' P ε'))
    (et : CDerD16 Sg 𝓔 (axD16 𝔸) (.eqLab b L t t' M)) (er : CDerD16 Sg 𝓔 (axD16 𝔸) (.eqReg b M r r' P)) :
    CDerD16 Sg 𝓔 (axD16 𝔸) (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOnD16.ssubst_eqReg_of_noRoInv (CLawD16.substClosed ax_substClosedD16) hR ht ht' hr hr' et er

/-- **(S4), at the heap equations, for equations**, in a label term. -/
theorem ssubst_eqLabD16 {b : Bool} {t' : CTmD16 (thrD16 𝔸) Γ l₀ (.lab l)}
    {s s' : CTmD16 (thrD16 𝔸) Γ l (.lab k)} {K : LTyRD16 (thrD16 𝔸).parts Γ k}
    (ht : CDerD16 Sg 𝓔 (axD16 𝔸) (.lab .part L t M)) (ht' : CDerD16 Sg 𝓔 (axD16 𝔸) (.lab .part L t' M))
    (hs : CDerOnD16 Sg 𝓔 (axD16 𝔸) R (.lab .part M s K))
    (hs' : CDerOnD16 Sg 𝓔 (axD16 𝔸) R (.lab .part M s' K))
    (et : CDerD16 Sg 𝓔 (axD16 𝔸) (.eqLab b L t t' M)) (es : CDerD16 Sg 𝓔 (axD16 𝔸) (.eqLab b M s s' K)) :
    CDerD16 Sg 𝓔 (axD16 𝔸) (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOnD16.ssubst_eqLab_of_noRoInv (CLawD16.substClosed ax_substClosedD16) hR ht ht' hs hs' et es

end Stoup

end Std

end SSA
