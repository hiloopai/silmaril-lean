module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaEtaVal.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/MetaRewrite.lean`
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

theorem rewrite_typing {μ : Mode} {A : SSA.Std.sigD16.Ty} (r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg)
    {v w : Tm SSA.Std.sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (hv : ∀ γ, (Designated.SC.Std.model 𝔸).val v.lg γ = (Designated.SC.Std.model 𝔸).val w.lg γ)
    (h : CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing ⟨by decide, by decide⟩ (fun _ h => h.1 rfl) (fun _ h => h.2 rfl)
    r hv

theorem prod_eta {μ : Mode} {A B : SSA.Std.sigD16.Ty} {v : Tm SSA.Std.sigD16 .pure ξ.ctx (.prod A B)}
    {r : CTm (thr 𝔸) (.prod A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ} {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε)) :
    CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε) :=
  h.prod_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun _ h => h.2.1 rfl)
    (fun _ h => h.2.2 rfl)

theorem rewrite_typing_at {μ : Mode} {A : SSA.Std.sigD16.Ty} (r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg)
    {v w : Tm SSA.Std.sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (hv : ∀ γ, (P.sat γ).Nonempty → (Designated.SC.Std.model 𝔸).val v.lg γ = (Designated.SC.Std.model 𝔸).val w.lg γ)
    (h : CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing_at ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (fun _ h => h.1 rfl) (fun _ h => h.2 rfl) r hv

theorem prod_eta_conv {μ : Mode} {A B : SSA.Std.sigD16.Ty} {v : Tm SSA.Std.sigD16 .pure ξ.ctx (.prod A B)}
    {r : CTm (thr 𝔸) (.prod A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
    (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε) :=
  h.prod_eta_conv CRuleD16.noRoInv_of_isGen (fun _ h => h.2.1 rfl) (fun _ h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩

theorem sum_eta {μ : Mode} {A B : SSA.Std.sigD16.Ty} {v : Tm SSA.Std.sigD16 .pure ξ.ctx (.sum A B)}
    {r : CTm (thr 𝔸) (.sum A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε) :=
  h.sum_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun _ h => h.2.1 rfl)
    (fun _ h => h.2.2 rfl)

theorem sum_eta_conv {μ : Mode} {A B : SSA.Std.sigD16.Ty} {v : Tm SSA.Std.sigD16 .pure ξ.ctx (.sum A B)}
    {r : CTm (thr 𝔸) (.sum A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) :=
  h.sum_eta_conv CRuleD16.noRoInv_of_isGen (fun _ h => h.2.1 rfl) (fun _ h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩

end SC.Std

end SSA.Va743ddf4
