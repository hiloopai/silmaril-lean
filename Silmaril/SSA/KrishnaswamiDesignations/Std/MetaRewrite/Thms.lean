module

public import Silmaril.SSA.KrishnaswamiValidity.Std.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaEtaVal.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.MetaBeta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/MetaRewrite.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {Sg : Ref.Specs (model 𝔸).toInterpretation}
  {Ax : Ref.CAx (thr 𝔸)} {l : sigD16.LTy} {L : Ref.LTyR (thr 𝔸).parts Γ l}

/-- **`rewrite` for typing at the standard model**, for two values equal in every environment. -/
theorem rewrite_typing {μ : Mode} {A : sigD16.Ty} (r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg)
    {v w : Tm sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (hv : ∀ γ, (model 𝔸).val v.lg γ = (model 𝔸).val w.lg γ)
    (h : CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing ⟨by decide, by decide⟩ (fun h => h.1 rfl) (fun h => h.2 rfl)
    r hv

/-- **(S7), ×-η at the standard model**, from left to right. -/
theorem prod_eta {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.prod A B)}
    {r : CTm (thr 𝔸) (.prod A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε)) :
    CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε) :=
  h.prod_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl)

/-- **`rewrite` for typing at the standard model**, for two values equal where the precondition
has a state. -/
theorem rewrite_typing_at {μ : Mode} {A : sigD16.Ty} (r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg)
    {v w : Tm sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (hv : ∀ γ, (P.sat γ).Nonempty → (model 𝔸).val v.lg γ = (model 𝔸).val w.lg γ)
    (h : CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing_at ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (fun h => h.1 rfl) (fun h => h.2 rfl) r hv

/-- **(S7), ×-η at the standard model**, from right to left. -/
theorem prod_eta_conv {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.prod A B)}
    {r : CTm (thr 𝔸) (.prod A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
    (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε) :=
  h.prod_eta_conv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩

/-- **(S7), +-η at the standard model**, from left to right. -/
theorem sum_eta {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.sum A B)}
    {r : CTm (thr 𝔸) (.sum A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε) :=
  h.sum_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl)

/-- **(S7), +-η at the standard model**, from right to left. -/
theorem sum_eta_conv {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.sum A B)}
    {r : CTm (thr 𝔸) (.sum A B :: Γ) ξ.c l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) :=
  h.sum_eta_conv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩

end SC.Std

end SSA.Designated
