module

public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/SubstLemmas.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_iter: the algebra of renaming and substitution

Identities between terms: renamings and pure substitutions compose, the identity acts
trivially, and subsumption commutes with both.  These are the "standard facts" of
proofs.md §0.4 for λ_iter, used by the syntactic results of proofs.md §2 and §6.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-! ## Renamings -/

@[simp]
theorem Ren.lift_id {Γ : Ctx S} {A : S.Ty} : (Ren.id Γ).lift (A := A) = Ren.id (A :: Γ) := by
  funext B x; cases x <;> rfl

theorem Ren.lift_comp {Γ Δ Θ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (ρ.comp ρ').lift (A := A) = ρ.lift.comp ρ'.lift := by
  funext B x; cases x <;> rfl

@[simp]
theorem Ren.id_comp {Γ Δ : Ctx S} (ρ : Ren Γ Δ) : (Ren.id Γ).comp ρ = ρ := rfl

@[simp]
theorem Ren.comp_id {Γ Δ : Ctx S} (ρ : Ren Γ Δ) : ρ.comp (Ren.id Δ) = ρ := rfl

theorem Ren.wk_comp_lift {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) :
    (Ren.wk (A := A)).comp ρ.lift = ρ.comp Ren.wk := rfl

namespace Tm

@[simp]
theorem ren_id {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) : a.ren (Ren.id Γ) = a := by
  induction a <;> simp_all [Tm.ren, Ren.id]

theorem ren_ren {ε : Eff} {Γ Δ Θ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) (ρ : Ren Γ Δ)
    (ρ' : Ren Δ Θ) : (a.ren ρ).ren ρ' = a.ren (ρ.comp ρ') := by
  induction a generalizing Δ Θ <;> simp_all [Tm.ren, Ren.lift_comp, Ren.comp]

end Tm

/-! ## Substitutions -/

/-- A renaming, as a substitution. -/
def Subst.ofRen {Γ Δ : Ctx S} (ρ : Ren Γ Δ) : Subst Γ Δ := fun _ x => .var (ρ x)

/-- Composition of substitutions, in diagram order. -/
def Subst.comp {Γ Δ Θ : Ctx S} (σ : Subst Γ Δ) (τ : Subst Δ Θ) : Subst Γ Θ :=
  fun _ x => (σ x).subst τ

/-- Precompose a substitution with a renaming. -/
def Subst.renL {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (σ : Subst Δ Θ) : Subst Γ Θ := fun _ x => σ (ρ x)

/-- Postcompose a substitution with a renaming. -/
def Subst.renR {Γ Δ Θ : Ctx S} (σ : Subst Γ Δ) (ρ : Ren Δ Θ) : Subst Γ Θ :=
  fun _ x => (σ x).ren ρ

end SSA
