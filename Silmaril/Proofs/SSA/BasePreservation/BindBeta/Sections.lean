module

public import Silmaril.SSA.BasePreservation.BindBeta.Defs

/-! Explicit sections for an alias, an ignored binding and a pair of bindings. -/

public section

namespace SSA.BasePreservation.BindBeta.Proofs
open Ref SSA.Std BaseStructure

variable {Γ : Ctx sig} {A B : sig.Ty}

private def restore : {Γ : Ctx sig} → {A B : sig.Ty} → Var Γ A → Var (A :: Γ) B → Var Γ B
  | _, _, _, x, .z => x
  | _, _, _, _, .s y => y

private theorem skip {C : sig.Ty} (x : Var Γ A) (y : Var (A :: Γ) B) :
    restore (x.s (B := C)) (Ren.wk.lift y) = (restore x y).s := by
  cases y <;> rfl

private theorem back (x : Var Γ A) (y : Var Γ B) : restore x (aliasVar x y) = y := by
  induction x generalizing B <;> cases y
  all_goals first | rfl | simp only [aliasVar, skip, *]

theorem selected (x : Var Γ A) : aliasVar x x = .z := by
  induction x <;> simp_all [aliasVar, Ren.lift]

private theorem plug (x : Var Γ A) (y : Var (A :: Γ) B) :
    ((Subst.id Γ).cons (.var x)) y = .var (restore x y) := by
  cases y <;> rfl

theorem alias_section (x : Var Γ A) : (aliasSubst x).comp ((Subst.id Γ).cons (.var x)) = Subst.id Γ := by
  funext X y
  simp only [Subst.comp, aliasSubst, Tm.subst, Tm.up_pure, plug, back]
  rfl

theorem pair_section {σ : Subst Γ (A :: Γ)} {τ : Subst (A :: Γ) (B :: A :: Γ)}
    {v : Tm sig .pure Γ A} {w : Tm sig .pure Γ B}
    (h : σ.comp ((Subst.id Γ).cons v) = Subst.id Γ)
    (k : τ.comp ((Subst.id (A :: Γ)).cons w.wk) = Subst.id (A :: Γ)) :
    (σ.comp τ).comp (((Subst.id Γ).cons v).cons w) = Subst.id Γ := by
  have e : ((Subst.id (A :: Γ)).cons w.wk).comp ((Subst.id Γ).cons v) =
      ((Subst.id Γ).cons v).cons w := by
    rw [Subst.cons_comp, Subst.id_comp, ← Tm.subst₁, Tm.subst₁_wk]
  rw [← e, SubstAlg.comp_assoc, ← SubstAlg.comp_assoc τ, k, Subst.id_comp, h]

end SSA.BasePreservation.BindBeta.Proofs
