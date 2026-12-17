module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.MetaAx.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/MetaAx.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Vff77e904.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ Δ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {ζ : Comp Δ}

variable {Sg : Specs (Designated.SC.Std.model 𝔸).toInterpretation} {𝓔 : Ref.CEffAlg (thr 𝔸)}

theorem cDer_iff_noFrame {j : CJudg (thr 𝔸) 𝓔} :
    CDer Sg.lift 𝓔 (ax 𝔸) j ↔ CDerOn Sg.lift 𝓔 (ax 𝔸)
      (fun _ c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  Ref.cDer_iff_noFrame' ax_frameClosed Heap.w1

theorem cDer_subst {j : CJudg (thr 𝔸) 𝓔} (h : CDer Sg.lift 𝓔 (ax 𝔸) j) {Δ : Ctx SSA.Std.sigD16}
    {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDer Sg.lift 𝓔 (ax 𝔸) (j.subst σ) :=
  h.subst' ax_substClosed σ

theorem cDer_wk {j : CJudg (thr 𝔸) 𝓔} (h : CDer Sg.lift 𝓔 (ax 𝔸) j) (A : SSA.Std.sigD16.Ty) :
    CDer Sg.lift 𝓔 (ax 𝔸) (j.wk A) :=
  h.wk' ax_substClosed A

section Stoup

variable {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .roInv) {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ}
  {l₀ l k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ l₀} {M : LTyR (thr 𝔸).parts Γ l} {t : CTm (thr 𝔸) Γ ξ l₀ (.lab l)}

include hR

theorem ssubst_reg {μ μ' : Mode} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn Sg.lift 𝓔 (ax 𝔸) R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDer Sg.lift 𝓔 (ax 𝔸) (.lab μ' L t M)) :
    CDer Sg.lift 𝓔 (ax 𝔸) (.reg μ' L (r.ssubst t) P ε) :=
  hr.ssubst_reg_of_noRoInv (Vff77e904.Ref.CLaw.substClosed ax_substClosed) hR hμ ht

theorem ssubst_lab {μ μ' : Mode} {s : CTm (thr 𝔸) Γ ξ l (.lab k)} {K : LTyR (thr 𝔸).parts Γ k}
    (hs : CDerOn Sg.lift 𝓔 (ax 𝔸) R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDer Sg.lift 𝓔 (ax 𝔸) (.lab μ' L t M)) :
    CDer Sg.lift 𝓔 (ax 𝔸) (.lab μ' L (s.ssubst t) K) :=
  hs.ssubst_lab_of_noRoInv (Vff77e904.Ref.CLaw.substClosed ax_substClosed) hR hμ ht

theorem ssubst_eqReg {b : Bool} {t' : CTm (thr 𝔸) Γ ξ l₀ (.lab l)} {r r' : CTm (thr 𝔸) Γ ξ l .reg}
    {P : CAssn (thr 𝔸) Γ} {ε ε' : 𝓔.E Γ} (ht : CDer Sg.lift 𝓔 (ax 𝔸) (.lab .part L t M))
    (ht' : CDer Sg.lift 𝓔 (ax 𝔸) (.lab .part L t' M))
    (hr : CDerOn Sg.lift 𝓔 (ax 𝔸) R (.reg .part M r P ε))
    (hr' : CDerOn Sg.lift 𝓔 (ax 𝔸) R (.reg .part M r' P ε'))
    (et : CDer Sg.lift 𝓔 (ax 𝔸) (.eqLab b L t t' M)) (er : CDer Sg.lift 𝓔 (ax 𝔸) (.eqReg b M r r'
        P)) :
    CDer Sg.lift 𝓔 (ax 𝔸) (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOn.ssubst_eqReg_of_noRoInv (Vff77e904.Ref.CLaw.substClosed ax_substClosed) hR ht ht' hr hr' et er

theorem ssubst_eqLab {b : Bool} {t' : CTm (thr 𝔸) Γ ξ l₀ (.lab l)}
    {s s' : CTm (thr 𝔸) Γ ξ l (.lab k)} {K : LTyR (thr 𝔸).parts Γ k}
    (ht : CDer Sg.lift 𝓔 (ax 𝔸) (.lab .part L t M)) (ht' : CDer Sg.lift 𝓔 (ax 𝔸) (.lab .part L t'
        M))
    (hs : CDerOn Sg.lift 𝓔 (ax 𝔸) R (.lab .part M s K))
    (hs' : CDerOn Sg.lift 𝓔 (ax 𝔸) R (.lab .part M s' K))
    (et : CDer Sg.lift 𝓔 (ax 𝔸) (.eqLab b L t t' M)) (es : CDer Sg.lift 𝓔 (ax 𝔸) (.eqLab b M s s'
        K)) :
    CDer Sg.lift 𝓔 (ax 𝔸) (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOn.ssubst_eqLab_of_noRoInv (Vff77e904.Ref.CLaw.substClosed ax_substClosed) hR ht ht' hs hs' et es

end Stoup

end SC.Std

end SSA.Va743ddf4
