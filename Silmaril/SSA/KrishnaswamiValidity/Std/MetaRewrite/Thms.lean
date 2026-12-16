module

public import Silmaril.SSA.Krishnaswami9BA.Std.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaEtaVal.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.MetaBeta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/MetaRewrite.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {Sg : Ref.SpecsD16 (modelD16 𝔸)}
  {Ax : Ref.CAx9BA (thrD16 𝔸)} {l : sigD16.LTy} {L : Ref.LTyRD16 (thrD16 𝔸).parts Γ l}

/-- **`rewrite` for typing at the standard model**, for two values equal in every environment. -/
theorem Graded.rewrite_typing {μ : Mode} {A : sigD16.Ty} (r : CTm9BA (thrD16 𝔸) (A :: Γ) ξ.c l .reg)
    {v w : Tm sigD16 .pure ξ.ctx A} {P : CAssnD16 (thrD16 𝔸) Γ} {ε : (Graded.eff 𝔸).E Γ}
    (hv : ∀ γ, (modelD16 𝔸).val v.lg γ = (modelD16 𝔸).val w.lg γ)
    (h : Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ v) P ε)) :
    Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing ⟨by decide, by decide⟩ (fun h => h.1 rfl) (fun h => h.2 rfl)
    r hv

/-- **(S7), ×-η at the standard model**, from left to right. -/
theorem Graded.prod_eta {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.prod A B)}
    {r : CTm9BA (thrD16 𝔸) (.prod A B :: Γ) ξ.c l .reg} {P : CAssnD16 (thrD16 𝔸) Γ} {ε : (Graded.eff 𝔸).E Γ}
    (h : Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε)) :
    Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε) :=
  h.prod_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl)

/-- **`rewrite` for typing at the standard model**, for two values equal where the precondition
has a state. -/
theorem Graded.rewrite_typing_at {μ : Mode} {A : sigD16.Ty} (r : CTm9BA (thrD16 𝔸) (A :: Γ) ξ.c l .reg)
    {v w : Tm sigD16 .pure ξ.ctx A} {P : CAssnD16 (thrD16 𝔸) Γ} {ε : (Graded.eff 𝔸).E Γ}
    (hv : ∀ γ, (P.sat γ).Nonempty → (modelD16 𝔸).val v.lg γ = (modelD16 𝔸).val w.lg γ)
    (h : Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ v) P ε)) :
    Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing_at ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (fun h => h.1 rfl) (fun h => h.2 rfl) r hv

/-- **(S7), ×-η at the standard model**, from right to left. -/
theorem Graded.prod_eta_conv {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.prod A B)}
    {r : CTm9BA (thrD16 𝔸) (.prod A B :: Γ) ξ.c l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    {ε : (Graded.eff 𝔸).E Γ}
    (h : Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε)) :
    Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
    (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε) :=
  h.prod_eta_conv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩

/-- **(S7), +-η at the standard model**, from left to right. -/
theorem Graded.sum_eta {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.sum A B)}
    {r : CTm9BA (thrD16 𝔸) (.sum A B :: Γ) ξ.c l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    {ε : (Graded.eff 𝔸).E Γ}
    (h : Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε) :=
  h.sum_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl)

/-- **(S7), +-η at the standard model**, from right to left. -/
theorem Graded.sum_eta_conv {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure ξ.ctx (.sum A B)}
    {r : CTm9BA (thrD16 𝔸) (.sum A B :: Γ) ξ.c l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    {ε : (Graded.eff 𝔸).E Γ}
    (h : Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε)) :
    Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) :=
  h.sum_eta_conv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩

end Std

end SSA
