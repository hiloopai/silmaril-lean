module

public import Silmaril.SSA.BasePreservation.Escape.Defs
import Silmaril.SSA.Krishnaswami.Conc.MetaBeta.Thms

/-! One value can carry the support of the entire target context. -/

public section

namespace SSA.BasePreservation.Escape.Proofs

open Ref Nom SSA.Std BaseStructure BaseStructure.Standard SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {j : Site.J N}

private abbrev bundle : Ctx sig → sig.Ty
  | [] => .unit
  | A :: Γ => .prod (bundle Γ) A

private def collect : (Γ : Ctx sig) → Tm sig .pure Γ (bundle Γ)
  | [] => .unit
  | _ :: Γ => .pair (collect Γ).wk (.var .z)

private theorem support (γ : (model N).env Γ) :
    supp (𝔸 := N) ((model N).val (collect Γ) γ) = supp γ := by
  induction Γ with
  | nil => cases γ; rfl
  | cons A Γ ih =>
    obtain ⟨γ, x⟩ := γ
    simp only [collect, Model.val, Model.var, Tm.wk, Model.val_ren]
    rw [(model N).renEnv_wk (A := A)]
    change supp (𝔸 := N) ((model N).val (collect Γ) γ, x) = supp (γ, x)
    rw [supp_prod, supp_prod, ih]

private theorem forget {X : sig.CTy} {l : sig.LTy} {A : sig.Ty} (t : RTm (model N) Γ l X)
    (σ : Subst Γ Δ) (v : Tm sig .pure Δ A) : t.wk.subst (σ.cons v) = t.subst σ := by
  rw [wk_eq_subst, subst_subst, Subst.wk_comp_cons]

theorem wk_subst (j : Site.J N) (A : sig.Ty) :
    subst (heapSubst N) j (Subst.ofRen (Ren.wk (A := A))) = wk A j := by
  cases j <;> simp only [wk, subst, ctx, ← wk_eq_subst, LTyR.substS_ofRen, Assn.substS_ofRen,
    ← LTyR.wk_eq_ren, ← Assn.wk_eq_ren]
  rfl

theorem subst_of_weaken (h : ∀ A, Proven (wk A j)) (σ : Subst (ctx j) Δ) :
    Proven (subst (heapSubst N) j σ) := by
  have hs (δ : (model N).env Δ) :
      supp (𝔸 := N) ((model N).substEnv (σ.cons (collect Δ)) δ) = supp δ := by
    rw [Model.substEnv_cons, supp_cons, support, Finset.union_eq_right.mpr (supp_substEnv σ δ)]
  revert σ
  cases j <;> simp only [ctx] <;> intro σ hs
  all_goals have d := der_subst (heapSubst N) (h (bundle Δ)) (σ.cons (collect Δ)) hs
  all_goals
    simp only [subst, wk, ctx, forget, LTyR.substS_wk_cons, Assn.substS_wk_cons] at d
    exact d

end SSA.BasePreservation.Escape.Proofs
