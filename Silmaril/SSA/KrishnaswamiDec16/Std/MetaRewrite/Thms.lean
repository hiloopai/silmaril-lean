module

public import Silmaril.SSA.KrishnaswamiRevised.Std.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaEtaVal.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.MetaBeta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaRewrite.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {Sg : Ref.SpecsD16 (modelD16 𝔸)}
  {Ax : Ref.CAxD16 (thrD16 𝔸)} {l : sigD16.LTy} {L : Ref.LTyRD16 (thrD16 𝔸).parts Γ l}

/-- **`rewrite` for typing at the standard model**, for two values equal in every environment. -/
theorem rewrite_typingD16 {μ : Mode} {A : sigD16.Ty} (r : CTmD16 (thrD16 𝔸) (A :: Γ) l .reg)
    {v w : Tm sigD16 .pure Γ A} {P : CAssnD16 (thrD16 𝔸) Γ} {ε : (effD16 𝔸).E Γ}
    (hv : ∀ γ, (modelD16 𝔸).val v γ = (modelD16 𝔸).val w γ)
    (h : CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing ⟨by decide, by decide⟩ (fun h => h.1 rfl) (fun h => h.2 rfl)
    r hv

/-- **(S7), ×-η at the standard model**, from left to right. -/
theorem prod_etaD16 {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure Γ (.prod A B)}
    {r : CTmD16 (thrD16 𝔸) (.prod A B :: Γ) l .reg} {P : CAssnD16 (thrD16 𝔸) Γ} {ε : (effD16 𝔸).E Γ}
    (h : CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.letpair v (r.subst Subst.pair)) P ε)) :
    CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε) :=
  h.prod_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl)

/-- **`rewrite` for typing at the standard model**, for two values equal where the precondition
has a state. -/
theorem rewrite_typing_at {μ : Mode} {A : sigD16.Ty} (r : CTmD16 (thrD16 𝔸) (A :: Γ) l .reg)
    {v w : Tm sigD16 .pure Γ A} {P : CAssnD16 (thrD16 𝔸) Γ} {ε : (effD16 𝔸).E Γ}
    (hv : ∀ γ, (P.sat γ).Nonempty → (modelD16 𝔸).val v γ = (modelD16 𝔸).val w γ)
    (h : CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing_at ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (fun h => h.1 rfl) (fun h => h.2 rfl) r hv

/-- **(S7), ×-η at the standard model**, from right to left. -/
theorem prod_eta_conv {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure Γ (.prod A B)}
    {r : CTmD16 (thrD16 𝔸) (.prod A B :: Γ) l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    {ε : (effD16 𝔸).E Γ}
    (h : CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
    (.reg μ L (.letpair v (r.subst Subst.pair)) P ε) :=
  h.prod_eta_conv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩

/-- **(S7), +-η at the standard model**, from left to right. -/
theorem sum_eta {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure Γ (.sum A B)}
    {r : CTmD16 (thrD16 𝔸) (.sum A B :: Γ) l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    {ε : (effD16 𝔸).E Γ}
    (h : CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε) :=
  h.sum_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl)

/-- **(S7), +-η at the standard model**, from right to left. -/
theorem sum_eta_conv {μ : Mode} {A B : sigD16.Ty} {v : Tm sigD16 .pure Γ (.sum A B)}
    {r : CTmD16 (thrD16 𝔸) (.sum A B :: Γ) l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    {ε : (effD16 𝔸).E Γ}
    (h : CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε)) :
    CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) :=
  h.sum_eta_conv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩

end Std

end SSA
