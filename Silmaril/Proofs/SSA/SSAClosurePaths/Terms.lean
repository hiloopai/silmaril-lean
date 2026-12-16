module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Guard
public import Silmaril.SSA.SSAClosurePaths.Schedule.Defs

/-! Terms inspect only the supplied prefix and commute with value renaming. -/

public section

namespace SSA.Closure.Paths.Proofs

open Process

variable {M : Schema} (I : Runtime M) {Z : Type}
  {Γ Δ : Ctx M.sig} {A : M.T} {ε : Eff}

theorem term_near (t : Tm M.sig ε Γ A) (γ : I.ctx Γ) {k l : I.val A → Process I Z}
    {n : Nat} (h : Near n k l) : Agree n (term I t γ k) (term I t γ l) := by
  induction t with
  | var _ | unit => exact h _
  | pop _ _ ih | inl _ ih | inr _ ih => exact ih _ (fun _ => h _)
  | eop _ _ ih => exact ih _ (fun _ => Near.ask (fun _ => h _))
  | let_ _ _ i j | letpair _ _ i j => exact i _ (fun _ => j _ h)
  | pair _ _ i j => exact i _ (fun _ => j _ (fun _ => h _))
  | abort _ _ => exact fun _ _ => rfl
  | case _ _ _ i j t =>
    apply i
    rintro (x | y)
    · exact (j _ (fun a => (h a).tick.weaken)).tick.weaken
    · exact (t _ (fun a => (h a).tick.weaken)).tick.weaken
  | iter _ _ i j =>
    apply i
    apply loop_near
    intro f g he x
    apply j
    rintro (y | z)
    · exact (h y).tick.weaken
    · exact (he z).tick.weaken

theorem ren_lift (ρ : Ren Γ Δ) (γ : I.ctx Δ) (x : I.val A) :
    I.model.ren ρ.lift (γ, x) = (I.model.ren ρ γ, x) := by
  rw [I.model.ren_lift]
  rfl

theorem ren_wk (γ : I.ctx Γ) (x : I.val A) :
    I.model.ren (Ren.wk (Γ := Γ) (A := A)) (γ, x) = γ := by
  rw [I.model.ren_wk]
  rfl

theorem ren_comp {Θ : Ctx M.sig} (ρ : Ren Γ Δ) (σ : Ren Δ Θ) (γ : I.ctx Θ) :
    I.model.ren (ρ.comp σ) γ = I.model.ren ρ (I.model.ren σ γ) := by
  rw [I.model.ren_comp]
  rfl

theorem term_ren (t : Tm M.sig ε Γ A) (ρ : Ren Γ Δ) (γ : I.ctx Δ) (k : I.val A → Process I Z) :
    term I (t.ren ρ) γ k = term I t (I.model.ren ρ γ) k := by
  induction t generalizing Δ with
  | var x => rw [Tm.ren, term, term, ← I.model.ren_var]; rfl
  | unit => rfl
  | pop _ _ i | eop _ _ i | inl _ i | inr _ i | abort _ i => simp only [Tm.ren, term, i]
  | let_ _ _ i j | letpair _ _ i j | iter _ _ i j =>
    simp only [Tm.ren, term, i, j, I.model.ren_lift]; rfl
  | pair _ _ i j => simp only [Tm.ren, term, i, j]
  | case _ _ _ i j t => simp only [Tm.ren, term, i, j, t, I.model.ren_lift]; rfl

end SSA.Closure.Paths.Proofs
