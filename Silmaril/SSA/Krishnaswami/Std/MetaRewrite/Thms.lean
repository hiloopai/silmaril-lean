module

public import Silmaril.SSA.Krishnaswami.Conc.MetaEtaVal.Thms
public import Silmaril.SSA.Krishnaswami.Std.MetaBeta.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Std.MetaRewrite

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaRewrite.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The replacement of a value and ×-η at the standard model (notes/concurrent/theorems.md (S7))

The generators of the standard effect algebra do not depend on their arguments, so (F4) holds of
the thread generators.

* `Std.eff_threadCongr`: (F4) for the thread generators.
* `Std.rewrite_typing`: `r[v/z] : P ! ε` gives `r[w/z] : P ! ε` for `v` and `w` equal in every
  environment, for the derivations without `eq-effect`.
* `Std.prod_eta`: **(S7), ×-η, from left to right**, for the derivations without `ro-inv` and
  `eq-effect`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {Sg : Ref.Specs (model 𝔸)}
  {Ax : Ref.CAx (thr 𝔸)} {l : sig.LTy} {L : Ref.LTyR (thr 𝔸).parts Γ l}

/-- (F4) for the thread generators, at the standard model. -/
theorem eff_threadCongr : (eff 𝔸).ThreadCongr :=
  proof_eff_threadCongr

/-- **`rewrite` for typing at the standard model**, for two values equal in every environment. -/
theorem rewrite_typing {μ : Mode} {A : sig.Ty} (r : CTm (thr 𝔸) (A :: Γ) l .reg)
    {v w : Tm sig .pure Γ A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (hv : ∀ γ, (model 𝔸).val v γ = (model 𝔸).val w γ)
    (h : CDerOn Sg (eff 𝔸) Ax CRule.NoEqEffect (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg (eff 𝔸) Ax CRule.NoEqEffect (.reg μ L (r.subst₁ w) P ε) :=
  h.rewrite_typing eff_threadCongr ⟨by decide, by decide⟩ (fun h => h.1 rfl) (fun h => h.2 rfl)
    r hv

/-- **(S7), ×-η at the standard model**, from left to right. -/
theorem prod_eta {μ : Mode} {A B : sig.Ty} {v : Tm sig .pure Γ (.prod A B)}
    {r : CTm (thr 𝔸) (.prod A B :: Γ) l .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L (.letpair v (r.subst Subst.pair)) P ε)) :
    CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L (r.subst₁ v) P ε) :=
  h.prod_eta eff_threadCongr CRule.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl)

end Std

end SSA
