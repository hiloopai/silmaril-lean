module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MetaEtaVal.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.MetaBeta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/MetaRewrite.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (sigD16)
open _root_.SSA.Designated.SC.Std

open _root_.SSA.Specified.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {Sg : Designated.Ref.Specs (model 𝔸).toInterpretation}
  {Ax : Designated.Ref.CAx (thr 𝔸)} {l : sigD16.LTy} {L : Designated.Ref.LTyR (thr 𝔸).parts Γ l}

/-- **`rewrite` for typing at the standard model**, for two values equal in every environment. -/
theorem rewrite_typing {μ : Mode} {A : sigD16.Ty} (r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg)
    {v w : Tm sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (hv : ∀ γ, (model 𝔸).val v.lg γ = (model 𝔸).val w.lg γ)
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing ⟨by decide, by decide⟩ (fun h => h.1 rfl) (fun h => h.2 rfl)
    r hv

/-- **(S7), ×-η at the standard model**, from left to right. -/
theorem prod_eta {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.prod A B)}
    {r : CTm (thr 𝔸) (.prod A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε) :=
  h.prod_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl)

/-- **`rewrite` for typing at the standard model**, for two values equal where the precondition
has a state. -/
theorem rewrite_typing_at {μ : Mode} {A : sigD16.Ty} (r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg)
    {v w : Tm sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (hv : ∀ γ, (P.sat γ).Nonempty → (model 𝔸).val v.lg γ = (model 𝔸).val w.lg γ)
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing_at ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (fun h => h.1 rfl) (fun h => h.2 rfl) r hv

/-- **(S7), ×-η at the standard model**, from right to left. -/
theorem prod_eta_conv {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.prod A B)}
    {r : CTm (thr 𝔸) (.prod A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
    (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε) :=
  h.prod_eta_conv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩

/-- **(S7), +-η at the standard model**, from left to right. -/
theorem sum_eta {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.sum A B)}
    {r : CTm (thr 𝔸) (.sum A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε) :=
  h.sum_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl)

/-- **(S7), +-η at the standard model**, from right to left. -/
theorem sum_eta_conv {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.sum A B)}
    {r : CTm (thr 𝔸) (.sum A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) :=
  h.sum_eta_conv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩

end SC.Std

end SSA.Specified
