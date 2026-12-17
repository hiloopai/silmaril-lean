module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.MetaAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/MetaAx.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Std (sigD16)
open SSA.Ref (CRuleD16)
open SSA.V60339516.Ref (CDer CDerOn)
open SSA.Vff77e904.Ref (CJudg)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ Δ : Ctx sigD16} {ξ : Comp Γ} {ζ : Comp Δ}

variable {Sg : Specs (model 𝔸).toInterpretation} {𝓔 : Vff77e904.Ref.CEffAlg (thr 𝔸)}

/-- All four frame rules are admissible for the standard heap axioms. -/
theorem cDer_iff_noFrame {j : CJudg (thr 𝔸) 𝓔} :
    CDer Sg.lift 𝓔 (ax 𝔸) j ↔ CDerOn Sg.lift 𝓔 (ax 𝔸)
      (fun _ c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  V2cf150ea.Ref.cDer_iff_noFrame' ax_frameClosed Heap.w1

/-- Substitute values in a derivable judgement. -/
theorem cDer_subst {j : CJudg (thr 𝔸) 𝓔} (h : CDer Sg.lift 𝓔 (ax 𝔸) j) {Δ : Ctx sigD16}
    {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDer Sg.lift 𝓔 (ax 𝔸) (j.subst σ) :=
  V2cf150ea.Ref.CDer.subst' ax_substClosed h σ

/-- Weaken a derivable judgement by a fresh variable. -/
theorem cDer_wk {j : CJudg (thr 𝔸) 𝓔} (h : CDer Sg.lift 𝓔 (ax 𝔸) j) (A : sigD16.Ty) :
    CDer Sg.lift 𝓔 (ax 𝔸) (j.wk A) :=
  V2cf150ea.Ref.CDer.wk' ax_substClosed h A

section Stoup

variable {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .roInv) {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l₀ l k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ l₀} {M : LTyR (thr 𝔸).parts Γ l} {t : CTm (thr 𝔸) Γ ξ l₀ (.lab l)}
include hR

/-- Substitute a typed label for the distinguished label in a region typing. -/
theorem ssubst_reg {μ μ' : Mode} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn Sg.lift 𝓔 (ax 𝔸) R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDer Sg.lift 𝓔 (ax 𝔸) (.lab μ' L t M)) :
    CDer Sg.lift 𝓔 (ax 𝔸) (.reg μ' L (r.ssubst t) P ε) :=
  hr.ssubst_reg_of_noRoInv (Vff77e904.Ref.CLaw.substClosed ax_substClosed) hR hμ ht

/-- Substitute a typed label for the distinguished label in a label typing. -/
theorem ssubst_lab {μ μ' : Mode} {s : CTm (thr 𝔸) Γ ξ l (.lab k)} {K : LTyR (thr 𝔸).parts Γ k}
    (hs : CDerOn Sg.lift 𝓔 (ax 𝔸) R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDer Sg.lift 𝓔 (ax 𝔸) (.lab μ' L t M)) :
    CDer Sg.lift 𝓔 (ax 𝔸) (.lab μ' L (s.ssubst t) K) :=
  hs.ssubst_lab_of_noRoInv (Vff77e904.Ref.CLaw.substClosed ax_substClosed) hR hμ ht

/-- Substitute equal label terms into an equation of regions. -/
theorem ssubst_eqReg {b : Bool} {t' : CTm (thr 𝔸) Γ ξ l₀ (.lab l)} {r r' : CTm (thr 𝔸) Γ ξ l .reg}
    {P : CAssn (thr 𝔸) Γ} {ε ε' : 𝓔.E Γ} (ht : CDer Sg.lift 𝓔 (ax 𝔸) (.lab .part L t M))
    (ht' : CDer Sg.lift 𝓔 (ax 𝔸) (.lab .part L t' M))
    (hr : CDerOn Sg.lift 𝓔 (ax 𝔸) R (.reg .part M r P ε))
    (hr' : CDerOn Sg.lift 𝓔 (ax 𝔸) R (.reg .part M r' P ε'))
    (et : CDer Sg.lift 𝓔 (ax 𝔸) (.eqLab b L t t' M)) (er : CDer Sg.lift 𝓔 (ax 𝔸) (.eqReg b M r r'
        P)) :
    CDer Sg.lift 𝓔 (ax 𝔸) (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  V60339516.Ref.CDerOn.ssubst_eqReg_of_noRoInv (Vff77e904.Ref.CLaw.substClosed ax_substClosed) hR ht ht' hr hr' et er

/-- Substitute equal label terms into an equation of label terms. -/
theorem ssubst_eqLab {b : Bool} {t' : CTm (thr 𝔸) Γ ξ l₀ (.lab l)}
    {s s' : CTm (thr 𝔸) Γ ξ l (.lab k)} {K : LTyR (thr 𝔸).parts Γ k}
    (ht : CDer Sg.lift 𝓔 (ax 𝔸) (.lab .part L t M)) (ht' : CDer Sg.lift 𝓔 (ax 𝔸) (.lab .part L t'
        M))
    (hs : CDerOn Sg.lift 𝓔 (ax 𝔸) R (.lab .part M s K))
    (hs' : CDerOn Sg.lift 𝓔 (ax 𝔸) R (.lab .part M s' K))
    (et : CDer Sg.lift 𝓔 (ax 𝔸) (.eqLab b L t t' M)) (es : CDer Sg.lift 𝓔 (ax 𝔸) (.eqLab b M s s'
        K)) :
    CDer Sg.lift 𝓔 (ax 𝔸) (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  V60339516.Ref.CDerOn.ssubst_eqLab_of_noRoInv (Vff77e904.Ref.CLaw.substClosed ax_substClosed) hR ht ht' hs hs' et es

end Stoup

end SSA.V2cf150ea.SC.Std
