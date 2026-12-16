module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaLaw.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLaw.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S}

/-- The laws are closed under frame, when the axioms are. -/
theorem CLawD16.frameClosed (hAx : CAxD16.FrameClosed Ax) : CLawD16.FrameClosed 𝓔 Ax :=
  CLawD16.proof_frameClosed hAx

/-- **(S5) Frame is admissible**, for typing and for equations: a derivable judgement is derivable
without the rules `frame`, if the axioms are closed under frame and the model has (W1), which the
rule `fix-unif` for names asks (`CTm.KeepsNames.star`). -/
theorem cDer_iff_noFrame'D16 (hAx : CAxD16.FrameClosed Ax) (hW1 : NomSepAlg.W1 𝔸 W) {j : CJudgD16 T 𝓔} :
    CDerD16 Sg 𝓔 Ax j ↔ CDerOnD16 Sg 𝓔 Ax
      (fun _ c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  cDer_iff_noFrameD16 (CLawD16.frameClosed hAx) hW1

theorem CTmD16.subst_ren_swap {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : CTmD16 T (B :: A :: Γ) l P) (σ : Subst Γ Δ) :
    (r.ren Ren.swap).subst σ.lift.lift = (r.subst σ.lift.lift).ren Ren.swap :=
  CTmD16.proof_subst_ren_swap r σ

theorem CTmD16.subst_ren_wk_lift {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : CTmD16 T (B :: Γ) l P) (σ : Subst Γ Δ) :
    (r.ren (Ren.wk (A := A)).lift).subst σ.lift.lift = (r.subst σ.lift).ren Ren.wk.lift :=
  CTmD16.proof_subst_ren_wk_lift r σ

theorem AssnD16.substS_ren_wk_lift {Γ Δ : Ctx S} {A B : S.Ty} (Q : AssnD16 I (B :: Γ))
    (σ : Subst Γ Δ) :
    (Q.ren (Ren.wk (A := A)).lift).substS σ.lift.lift = (Q.substS σ.lift).ren Ren.wk.lift :=
  AssnD16.proof_substS_ren_wk_lift Q σ

/-- A local term is local after a substitution. -/
theorem CTmD16.Local.subst {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {r : CTmD16 T Γ l P}
    (h : r.Local) (σ : Subst Γ Δ) : (r.subst σ).Local :=
  CTmD16.Local.proof_subst h σ

/-- A typing of a region after a substitution, as an image. -/
theorem CJudgD16.SubstImage.reg {Ty : CJudgD16 T 𝓔 → Prop} {Γ Δ : Ctx S} {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (σ : Subst Γ Δ)
    (h : Ty (.reg μ L r P ε)) :
    CJudgD16.SubstImage Ty (.reg μ (L.substS σ) (r.subst σ) (P.substS σ) (𝓔.subst σ ε)) :=
  CJudgD16.SubstImage.proof_reg σ h

/-- The laws are closed under substitution, when the axioms are. -/
theorem CLawD16.substClosed (hAx : CAxD16.SubstClosed Ax) : CLawD16.SubstClosed 𝓔 Ax :=
  CLawD16.proof_substClosed hAx

/-- **(S3) Substitution of values**, for typing and for equations: a derivable judgement is
derivable after a substitution, if the axioms are closed under substitution. -/
theorem CDerD16.subst' (hAx : CAxD16.SubstClosed Ax) {j : CJudgD16 T 𝓔} (h : CDerD16 Sg 𝓔 Ax j)
    {Δ : Ctx S} (σ : Subst j.ctx Δ) : CDerD16 Sg 𝓔 Ax (j.subst σ) :=
  h.subst (CLawD16.substClosed hAx) σ

/-- **(S2) Weakening**, for typing and for equations, if the axioms are closed under
substitution. -/
theorem CDerD16.wk' (hAx : CAxD16.SubstClosed Ax) {j : CJudgD16 T 𝓔} (h : CDerD16 Sg 𝓔 Ax j) (A : S.Ty) :
    CDerD16 Sg 𝓔 Ax (j.wk A) :=
  h.wk (CLawD16.substClosed hAx) A

/-- With no axiom, the axioms are closed under substitution and under frame. -/
theorem CAxD16.substClosed_empty : CAxD16.SubstClosed (T := T) (fun _ _ _ _ => False) :=
  fun _ h => h

theorem CAxD16.frameClosed_empty : CAxD16.FrameClosed (T := T) (fun _ _ _ _ => False) :=
  fun _ h => h

end Ref

end SSA
