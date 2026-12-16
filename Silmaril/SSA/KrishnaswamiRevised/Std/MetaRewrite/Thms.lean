module

public import Silmaril.SSA.Krishnaswami.Std.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaEtaVal.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.MetaBeta.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Std.MetaRewrite

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaRewrite.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {Sg : Ref.Specs (model 𝔸)}
  {Ax : Ref.CAx (thr 𝔸)} {l : sig.LTy} {L : Ref.LTyR (thr 𝔸).parts Γ l}

/-- (F4) for the thread generators, at the standard model. -/
theorem eff_threadCongrRev : (effRev 𝔸).ThreadCongr :=
  proof_eff_threadCongrRev

/-- **`rewrite` for typing at the standard model**, for two values equal in every environment. -/
theorem rewrite_typingRev {μ : Mode} {A : sig.Ty} (r : CTm (thr 𝔸) (A :: Γ) l .reg)
    {v w : Tm sig .pure Γ A} {P : CAssn (thr 𝔸) Γ} {ε : (effRev 𝔸).E Γ}
    (hv : ∀ γ, (model 𝔸).val v γ = (model 𝔸).val w γ)
    (h : CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoEqEffect (.reg μ L (r.subst₁ v) P ε)) :
    CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoEqEffect (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing eff_threadCongrRev ⟨by decide, by decide⟩ (fun h => h.1 rfl) (fun h => h.2 rfl)
    r hv

/-- **(S7), ×-η at the standard model**, from left to right. -/
theorem prod_etaRev {μ : Mode} {A B : sig.Ty} {v : Tm sig .pure Γ (.prod A B)}
    {r : CTm (thr 𝔸) (.prod A B :: Γ) l .reg} {P : CAssn (thr 𝔸) Γ} {ε : (effRev 𝔸).E Γ}
    (h : CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv (.reg μ L (.letpair v (r.subst Subst.pair)) P ε)) :
    CDerOnRev Sg (effRev 𝔸) Ax CRuleRev.NoRoInv (.reg μ L (r.subst₁ v) P ε) :=
  h.prod_eta eff_threadCongrRev CRuleRev.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl)

end Std

end SSA
