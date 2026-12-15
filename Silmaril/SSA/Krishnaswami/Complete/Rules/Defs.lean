module

public import Silmaril.SSA.Krishnaswami.Complete.Inst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Rules.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_iter: more derived rules (support for completeness of λ_iter, stage 3)

Derived rules of the equational theory `Eqv` that the proof that every term denotes itself
(`SSA/Complete/Complete.lean`) uses, beyond those of `SSA/Iter/Derived.lean`.

* `Eqv.case_case`: the commuting conversion of a `case` whose scrutinee is a `case`.
* `Eqv.letpair_pure`: `let (x, y) = v; c ≈ c[π₁ v/x, π₂ v/y]` for pure `v`.
* `Tm.app e a`, the pure term `e` in one variable applied to the computation `a`, that is
  `let x = a; e⟨x⟩`, and its rules `Eqv.app_pure`, `Eqv.let_app`, `Eqv.app_let`, `Eqv.app_app`,
  `Eqv.app_var`.
* `Subst.lift_eq`, `Subst.renR_cons`, …: identities that bring a substitution to the form
  `(… .cons v₁) … .cons vₙ`.

Nothing here is an item of proofs.md.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open Tm

/-! ## Substitutions in the form `σ.cons v` -/

@[tmnorm] theorem Subst.renR_apply {Γ Δ Θ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (ρ : Ren Δ Θ)
    (x : Var Γ A) : Subst.renR σ ρ x = (σ x).ren ρ := rfl

@[tmnorm] theorem Subst.comp_apply {Γ Δ Θ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (τ : Subst Δ Θ)
    (x : Var Γ A) : σ.comp τ x = (σ x).subst τ := rfl

@[tmnorm] theorem Subst.renL_apply {Γ Δ Θ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (σ : Subst Δ Θ)
    (x : Var Γ A) : Subst.renL ρ σ x = σ (ρ x) := rfl

/-- A lifted substitution, as an extension of its weakening. -/
theorem Subst.lift_eq {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) :
    σ.lift (A := A) = (Subst.renR σ Ren.wk).cons (.var .z) := by
  funext B x; cases x <;> rfl

theorem Subst.renR_cons {Γ Δ Θ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A)
    (ρ : Ren Δ Θ) : Subst.renR (σ.cons v) ρ = (Subst.renR σ ρ).cons (v.ren ρ) := by
  funext B x; cases x <;> rfl

/-! ## Applying a pure term in one variable to a computation -/

/-- `e.app a` is `let x = a; e⟨x⟩`: the pure term `e` in one variable, applied to `a`. -/
def Tm.app {Γ : Ctx S} {A B : S.Ty} (e : Tm S .pure [A] B) (a : Tm S .imp Γ A) : Tm S .imp Γ B :=
  .let_ a (e.inst (.var .z)).up

end SSA
