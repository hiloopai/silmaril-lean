module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaEtaVal.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaSimAt.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/MetaRewrite.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {Sg : Designated.Ref.Specs (model 𝔸).toInterpretation}
  {Ax : Designated.Ref.CAx (thr 𝔸)} {l : sigD16.LTy} {L : Designated.Ref.LTyR (thr 𝔸).parts Γ l}

theorem rewrite_typing {μ : Mode} {A : sigD16.Ty} (r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg)
    {v w : Tm sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (hv : ∀ γ, (model 𝔸).val v.lg γ = (model 𝔸).val w.lg γ)
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffect) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffect) (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing ⟨by decide, by decide⟩ (fun _ h => h.1 rfl) (fun _ h => h.2 rfl)
    r hv

theorem prod_eta {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.prod A B)}
    {r : CTm (thr 𝔸) (.prod A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv)
      (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv) (.reg μ L (r.subst₁ v) P ε) :=
  h.prod_eta CRule.noRoInv_of_isGen CRule.noRo_noRoInv (fun _ h => h.2.2.1 rfl)
    (fun _ h => h.2.2.2 rfl)

theorem rewrite_typing_at {μ : Mode} {A : sigD16.Ty} (r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg)
    {v w : Tm sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (hv : ∀ γ, (P.sat γ).Nonempty → (model 𝔸).val v.lg γ = (model 𝔸).val w.lg γ)
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffect) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffect) (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing_at ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (fun _ h => h.1 rfl) (fun _ h => h.2 rfl) r hv

theorem prod_eta_conv {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.prod A B)}
    {r : CTm (thr 𝔸) (.prod A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv)
    (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε) :=
  h.prod_eta_conv CRule.noRoInv_of_isGen (fun _ h => h.2.2.1 rfl) (fun _ h => h.2.2.2 rfl)
    ⟨by decide, by decide, by decide, by decide⟩

theorem sum_eta {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.sum A B)}
    {r : CTm (thr 𝔸) (.sum A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv)
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv) (.reg μ L (r.subst₁ v) P ε) :=
  h.sum_eta CRule.noRoInv_of_isGen CRule.noRo_noRoInv (fun _ h => h.2.2.1 rfl)
    (fun _ h => h.2.2.2 rfl)

theorem sum_eta_conv {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.sum A B)}
    {r : CTm (thr 𝔸) (.sum A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv)
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) :=
  h.sum_eta_conv CRule.noRoInv_of_isGen (fun _ h => h.2.2.1 rfl) (fun _ h => h.2.2.2 rfl)
    ⟨by decide, by decide, by decide, by decide⟩

end SSA.V029ee33c.SC.Std
