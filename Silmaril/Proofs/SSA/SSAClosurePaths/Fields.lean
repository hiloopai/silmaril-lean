module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Terms

/-! Projections out of a closure packet introduce neither effects nor jumps. -/

public section

namespace SSA.Closure.Paths.Proofs

variable {M : Schema} (I : Runtime M) {Z : Type}
  {Γ Δ : Ctx M.sig} {A B : M.sig.Ty} {ε : Eff}

private def Quiet (v : Tm M.sig .pure Γ A) : Prop :=
  ∀ (ε : Eff) (γ : I.ctx Γ) {Z : Type} (k : I.val A → Process I Z),
    term I (v.up (ε := ε)) γ k = k (I.model.interpP v γ)

private def QuietSub (σ : Subst Γ Δ) := ∀ ⦃A⦄ (i : Var Γ A), Quiet I (σ i)

private theorem quiet_var (i : Var Γ A) : Quiet I (.var i) := by
  intro ε γ Z k
  rw [Tm.up, term, Interp.interpP]

private theorem quiet_proj {v : Tm M.sig .pure Γ (.prod A B)} (h : Quiet I v) :
    Quiet I v.pr₁ ∧ Quiet I v.pr₂ := by
  constructor <;> intro ε γ Z k
  · rw [Tm.pr₁, Tm.up, term, h, Tm.up, term, Interp.interpP, Interp.interpP]; rfl
  · rw [Tm.pr₂, Tm.up, term, h, Tm.up, term, Interp.interpP, Interp.interpP]; rfl

private theorem quiet_lift {σ : Subst Γ Δ} (h : QuietSub I σ) : QuietSub I (σ.lift (A := A)) := by
  intro T x
  cases x with
  | z => exact quiet_var I _
  | s i =>
    intro ε γ Z k
    rw [Subst.lift, Tm.up_wk, term_ren, h i, I.model.interpP_ren]
    rfl

private theorem term_subst (t : Tm M.sig ε Γ A) {σ : Subst Γ Δ} (h : QuietSub I σ)
    (δ : I.ctx Δ) (k : I.val A → Process I Z) :
    term I (t.subst σ) δ k = term I t (I.model.subst σ δ) k := by
  induction t generalizing Δ with
  | var x => rw [Tm.subst, h x, term, ← I.model.subst_var]; rfl
  | unit => rfl
  | pop _ _ i | eop _ _ i | inl _ i | inr _ i | abort _ i => simp only [Tm.subst, term, i h]
  | let_ _ _ i j | iter _ _ i j =>
    simp only [Tm.subst, term, i h, j (quiet_lift I h), I.model.subst_lift]; rfl
  | letpair _ _ i j =>
    simp only [Tm.subst, term, i h, j (quiet_lift I (quiet_lift I h)), I.model.subst_lift]; rfl
  | pair _ _ i j => simp only [Tm.subst, term, i h, j h]
  | case _ _ _ i j t =>
    simp only [Tm.subst, term, i h, j (quiet_lift I h), t (quiet_lift I h), I.model.subst_lift]; rfl

private theorem quiet_unpack (E : Ctx M.sig) (v : Tm M.sig .pure Γ (Schema.frame E))
    (h : Quiet I v) : QuietSub I (unpack E v) := by
  induction E with
  | nil => exact fun _ x => nomatch x
  | cons A E ih =>
    obtain ⟨hf, hs⟩ := quiet_proj I h
    intro T x
    cases x with
    | z => exact hs
    | s i => exact ih _ hf i

theorem term_unpack (E : Ctx M.sig) (t : Tm M.sig ε E A)
    (δ : I.ctx Δ) (v : I.val (Schema.frame E)) (k : I.val A → Process I Z) :
    term I (t.subst (unpack E (.var .z))) (δ, v) k = term I t (I.locals E v) k := by
  erw [term_subst I t (quiet_unpack I E _ (quiet_var I .z)), unpack_eval, Interp.interpP, Interp.var_z]
  rfl

end SSA.Closure.Paths.Proofs
