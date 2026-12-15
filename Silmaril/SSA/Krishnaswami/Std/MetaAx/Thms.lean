module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaThen.Thms
public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Std.MetaAx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaAx.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S2)–(S5) at the standard model: the heap equations are closed under frame and substitution
(notes/concurrent/theorems.md 6.1)

* `Std.ax_frameClosed`, `Std.ax_substClosed`: the heap equations `Std.ax` are closed under frame
  and under substitution: the preconditions of `read`, `write-same` and `commute` are of the form
  `P ⊢ X ∗ ⊤`, and the others have none.
* `Std.cDer_iff_noFrame`: **(S5)** for typing and for equations, with every rule.
* `Std.cDer_subst`, `Std.cDer_wk`: **(S3)** and **(S2)** for typing and for equations, with every
  rule.
* `Std.ssubst_reg`, `Std.ssubst_lab`: **(S4)** for typing, of a derivation with any rules but
  `ro-inv`.  `Std.ssubst_eqReg`, `Std.ssubst_eqLab`: **(S4)** for equations, with the typings of the
  four terms, those of the two bodies without `ro-inv`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ Δ : Ctx sig}

theorem pt_substS (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
    (σ : Subst Γ Δ) : (pt (𝔸 := 𝔸) l w).substS σ = pt (l.subst σ) (w.subst σ) :=
  proof_pt_substS l w σ

theorem ptAny_substS (l : Tm sig .pure Γ (.base .loc)) (σ : Subst Γ Δ) :
    (ptAny (𝔸 := 𝔸) l).substS σ = ptAny (l.subst σ) :=
  proof_ptAny_substS l σ

theorem tm_subst_pair {A B : sig.Ty} (v : Tm sig .pure Γ A) (w : Tm sig .pure Γ B)
    (σ : Subst Γ Δ) : (Tm.pair v w).subst σ = .pair (v.subst σ) (w.subst σ) :=
  proof_tm_subst_pair v w σ

/-- An entailment of `X ∗ ⊤`, after a substitution. -/
theorem entails_substS_star_top {P : CAssn (thr 𝔸) Γ} {X : Ref.Assn (model 𝔸) Γ}
    {X' : Ref.Assn (model 𝔸) Δ} (σ : Subst Γ Δ) (e : X.substS σ = X')
    (h : P.Entails ((liftA (thr 𝔸) X).star .top)) :
    (P.substS σ).Entails ((liftA (thr 𝔸) X').star .top) :=
  proof_entails_substS_star_top σ e h

/-- The heap equations are closed under frame. -/
theorem ax_frameClosed : CAx.FrameClosed (ax 𝔸) :=
  proof_ax_frameClosed

/-- The heap equations are closed under substitution. -/
theorem ax_substClosed : CAx.SubstClosed (ax 𝔸) :=
  proof_ax_substClosed

variable {Sg : Specs (model 𝔸)} {𝓔 : CEffAlg (thr 𝔸)}

/-- **(S5), at the heap equations**: a judgement, of typing or of equality, is derivable if and
only if it is derivable without `frame`. -/
theorem cDer_iff_noFrame {j : CJudg (thr 𝔸) 𝓔} :
    CDer Sg 𝓔 (ax 𝔸) j ↔ CDerOn Sg 𝓔 (ax 𝔸)
      (fun c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  Ref.cDer_iff_noFrame' ax_frameClosed

/-- **(S3), at the heap equations**: a derivable judgement, of typing or of equality, is derivable
after a substitution. -/
theorem cDer_subst {j : CJudg (thr 𝔸) 𝓔} (h : CDer Sg 𝓔 (ax 𝔸) j) {Δ : Ctx sig}
    (σ : Subst j.ctx Δ) : CDer Sg 𝓔 (ax 𝔸) (j.subst σ) :=
  h.subst' ax_substClosed σ

/-- **(S2), at the heap equations**: weakening. -/
theorem cDer_wk {j : CJudg (thr 𝔸) 𝓔} (h : CDer Sg 𝓔 (ax 𝔸) j) (A : sig.Ty) :
    CDer Sg 𝓔 (ax 𝔸) (j.wk A) :=
  h.wk' ax_substClosed A

section Stoup

variable {R : CRule → Prop} (hR : ∀ c, R c → c ≠ .roInv) {Γ : Ctx sig} {l₀ l k : sig.LTy}
  {L : LTyR (thr 𝔸).parts Γ l₀} {M : LTyR (thr 𝔸).parts Γ l} {t : CTm (thr 𝔸) Γ l₀ (.lab l)}

include hR

/-- **(S4), at the heap equations**, for a region typed without `ro-inv`. -/
theorem ssubst_reg {μ μ' : Mode} {r : CTm (thr 𝔸) Γ l .reg} {P : CAssn (thr 𝔸) Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn Sg 𝓔 (ax 𝔸) R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDer Sg 𝓔 (ax 𝔸) (.lab μ' L t M)) :
    CDer Sg 𝓔 (ax 𝔸) (.reg μ' L (r.ssubst t) P ε) :=
  hr.ssubst_reg_of_noRoInv (CLaw.substClosed ax_substClosed) hR hμ ht

/-- **(S4), at the heap equations**, for a label term typed without `ro-inv`. -/
theorem ssubst_lab {μ μ' : Mode} {s : CTm (thr 𝔸) Γ l (.lab k)} {K : LTyR (thr 𝔸).parts Γ k}
    (hs : CDerOn Sg 𝓔 (ax 𝔸) R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDer Sg 𝓔 (ax 𝔸) (.lab μ' L t M)) :
    CDer Sg 𝓔 (ax 𝔸) (.lab μ' L (s.ssubst t) K) :=
  hs.ssubst_lab_of_noRoInv (CLaw.substClosed ax_substClosed) hR hμ ht

/-- **(S4), at the heap equations, for equations**, in a region. -/
theorem ssubst_eqReg {b : Bool} {t' : CTm (thr 𝔸) Γ l₀ (.lab l)} {r r' : CTm (thr 𝔸) Γ l .reg}
    {P : CAssn (thr 𝔸) Γ} {ε ε' : 𝓔.E Γ} (ht : CDer Sg 𝓔 (ax 𝔸) (.lab .part L t M))
    (ht' : CDer Sg 𝓔 (ax 𝔸) (.lab .part L t' M))
    (hr : CDerOn Sg 𝓔 (ax 𝔸) R (.reg .part M r P ε))
    (hr' : CDerOn Sg 𝓔 (ax 𝔸) R (.reg .part M r' P ε'))
    (et : CDer Sg 𝓔 (ax 𝔸) (.eqLab b L t t' M)) (er : CDer Sg 𝓔 (ax 𝔸) (.eqReg b M r r' P)) :
    CDer Sg 𝓔 (ax 𝔸) (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOn.ssubst_eqReg_of_noRoInv (CLaw.substClosed ax_substClosed) hR ht ht' hr hr' et er

/-- **(S4), at the heap equations, for equations**, in a label term. -/
theorem ssubst_eqLab {b : Bool} {t' : CTm (thr 𝔸) Γ l₀ (.lab l)}
    {s s' : CTm (thr 𝔸) Γ l (.lab k)} {K : LTyR (thr 𝔸).parts Γ k}
    (ht : CDer Sg 𝓔 (ax 𝔸) (.lab .part L t M)) (ht' : CDer Sg 𝓔 (ax 𝔸) (.lab .part L t' M))
    (hs : CDerOn Sg 𝓔 (ax 𝔸) R (.lab .part M s K))
    (hs' : CDerOn Sg 𝓔 (ax 𝔸) R (.lab .part M s' K))
    (et : CDer Sg 𝓔 (ax 𝔸) (.eqLab b L t t' M)) (es : CDer Sg 𝓔 (ax 𝔸) (.eqLab b M s s' K)) :
    CDer Sg 𝓔 (ax 𝔸) (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOn.ssubst_eqLab_of_noRoInv (CLaw.substClosed ax_substClosed) hR ht ht' hs hs' et es

end Stoup

end Std

end SSA
