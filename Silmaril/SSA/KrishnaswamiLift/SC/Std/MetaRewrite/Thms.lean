module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaEtaVal.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaSimAt.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/MetaRewrite.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Std (sigD16)
open SSA.Ref (CRuleD16)
open SSA.V60339516.Ref (CDerOn)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {Sg : Specs (model 𝔸).toInterpretation}
  {Ax : CAx (thr 𝔸)} {l : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}

/-- Rewrite a pure argument by equality in every environment. -/
theorem rewrite_typing {μ : Mode} {A : sigD16.Ty} (r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg)
    {v w : Tm sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (hv : ∀ γ, (model 𝔸).val v.lg γ = (model 𝔸).val w.lg γ)
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing ⟨by decide, by decide⟩ (fun h => h.1 rfl) (fun h => h.2 rfl)
    r hv

/-- Contract a product η-expansion in a typing. -/
theorem prod_eta {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.prod A B)}
    {r : CTm (thr 𝔸) (.prod A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε) :=
  V2cf150ea.Ref.CDerOn.prod_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl)
    (fun h => h.2.1 rfl) (fun h => h.2.2 rfl) h

/-- It suffices to compare values where the precondition is inhabited. -/
theorem rewrite_typing_at {μ : Mode} {A : sigD16.Ty} (r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg)
    {v w : Tm sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (hv : ∀ γ, (P.sat γ).Nonempty → (model 𝔸).val v.lg γ = (model 𝔸).val w.lg γ)
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing_at ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (fun h => h.1 rfl) (fun h => h.2 rfl) r hv

/-- Expand a product argument without changing the declared effect. -/
theorem prod_eta_conv {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.prod A B)}
    {r : CTm (thr 𝔸) (.prod A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε) :=
  V2cf150ea.Ref.CDerOn.prod_eta_conv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩ h

/-- Contract a sum η-expansion in a typing. -/
theorem sum_eta {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.sum A B)}
    {r : CTm (thr 𝔸) (.sum A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε) :=
  V2cf150ea.Ref.CDerOn.sum_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl)
    (fun h => h.2.1 rfl) (fun h => h.2.2 rfl) h

/-- Expand a sum argument without changing the declared effect. -/
theorem sum_eta_conv {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.sum A B)}
    {r : CTm (thr 𝔸) (.sum A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) :=
  V2cf150ea.Ref.CDerOn.sum_eta_conv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩ h

end SSA.V2cf150ea.SC.Std
