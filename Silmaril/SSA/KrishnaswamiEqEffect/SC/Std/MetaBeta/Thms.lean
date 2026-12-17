module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/MetaBeta.lean`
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ}
  {Sg : Designated.Ref.Specs (Designated.SC.Std.model 𝔸).toInterpretation}
  {Ax : Designated.Ref.CAx (thr 𝔸)} {l : SSA.Std.sigD16.LTy} {L : Designated.Ref.LTyR (thr 𝔸).parts Γ l}

theorem arr_beta {μ : Mode} {A : SSA.Std.sigD16.Ty} {r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg}
    {v : Tm SSA.Std.sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ ε' : (Vff77e904.SC.Std.eff 𝔸).E Γ, CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P
        ε') ∧
      ((Vff77e904.SC.Std.eff 𝔸).fx ε').le ((Vff77e904.SC.Std.eff 𝔸).fx ε) :=
  h.arr_beta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun _ h => h.2.1 rfl) (fun _ h => h.2.2 rfl)

theorem arrBeta_left {b : Bool} {A : SSA.Std.sigD16.Ty} {r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg}
    {v : Tm SSA.Std.sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg .part L (.app (.lam r) v) P ε)) :
    CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.eqReg b L (.app (.lam r) v) (r.subst₁ v)
        P) :=
  h.arrBeta_left CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun _ h => h.2.1 rfl)
    (fun _ h => h.2.2 rfl) ⟨by decide, by decide, by decide⟩

end SC.Std

end SSA.Va743ddf4
