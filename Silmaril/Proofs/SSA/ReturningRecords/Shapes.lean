module

public import Silmaril.Proofs.SSA.ReturningRecords.Values
public import Silmaril.SSA.Krishnaswami.Complete.Inst.Defs

/-! Decompose a single variable as a finite sum of products. Its
payload may have arbitrary support and is never enumerated. -/

@[expose] public section
namespace SSA.ReturningRecords.Proofs

open Ref SSA.Std
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty}

def Tags : sig.Ty → Type
  | .zero => Empty
  | .unit | .base _ => Unit
  | .prod a b => Tags a × Tags b
  | .sum a b => Tags a ⊕ Tags b

instance tagsFinite (A : sig.Ty) : Fintype (Tags A) :=
  match A with
  | .base _ | .unit => inferInstanceAs (Fintype Unit)
  | .zero => inferInstanceAs (Fintype Empty)
  | .prod a b =>
    letI := tagsFinite a
    letI := tagsFinite b
    inferInstanceAs (Fintype (Tags a × Tags b))
  | .sum a b =>
    letI := tagsFinite a
    letI := tagsFinite b
    inferInstanceAs (Fintype (Tags a ⊕ Tags b))

def payload : (A : sig.Ty) → Tags A → sig.Ty
  | .zero, i => i.elim
  | .unit, _ => .unit
  | .base b, _ => .base b
  | .prod a b, i => .prod (payload a i.1) (payload b i.2)
  | .sum a _, .inl i => payload a i
  | .sum _ b, .inr i => payload b i

def build : (A : sig.Ty) → (i : Tags A) → ValTm Γ (payload A i) → ValTm Γ A
  | .zero, i, _ => i.elim
  | .unit, _, v => v
  | .base _, _, v => v
  | .prod a b, i, v => .pair (build a i.1 v.pr₁) (build b i.2 v.pr₂)
  | .sum a _, .inl i, v => .inl (build a i v)
  | .sum _ b, .inr i, v => .inr (build b i v)

def Exposed (N : Type) [DecidableEq N] [Infinite N] (v : ValTm Γ A) : Prop :=
  ∀ γ, Matches v ((model N).val v γ)

theorem exposed (i : Tags A) (v : ValTm Γ (payload A i)) : Exposed N (build A i v) := by
  intro γ
  induction A with
  | unit | base => trivial
  | zero => exact i.elim
  | prod a b f g =>
    simp only [build, Model.val]
    exact ⟨_, _, .refl _, f i.1 _, g i.2 _⟩
  | sum a b f g =>
    cases i with
    | inl i =>
      simp only [build, Model.val]
      exact ⟨_, .refl _, f i _⟩
    | inr i =>
      simp only [build, Model.val]
      exact ⟨_, .refl _, g i _⟩

theorem covers (x : (model N).ty A) :
    ∃ (i : Tags A) (a : (model N).ty (payload A i)), ∀ ⦃Γ⦄ (v : ValTm Γ (payload A i)) γ,
      (model N).val v γ = a → (model N).val (build A i v) γ = x := by
  induction A with
  | unit | base => exact ⟨(), x, fun _ _ _ h => h⟩
  | zero => exact x.elim
  | prod a b f g =>
    obtain ⟨i, x₁, h⟩ := f x.1
    obtain ⟨j, x₂, k⟩ := g x.2
    refine ⟨(i,j), (x₁,x₂), ?_⟩
    intro Γ v γ e
    change ValTm Γ (.prod (payload a i) (payload b j)) at v
    change (model N).val v γ = (x₁,x₂) at e
    simp only [build, Model.val]
    apply Prod.ext
    · apply h
      simp only [Tm.pr₁, Model.val, Model.var, e]
    · apply k
      simp only [Tm.pr₂, Model.val, Model.var, e]
  | sum a b f g =>
    cases x with
    | inl x =>
      obtain ⟨i, y, h⟩ := f x
      refine ⟨.inl i, y, fun _ v γ e => ?_⟩
      simp only [build, Model.val, h v γ e]
    | inr x =>
      obtain ⟨i, y, h⟩ := g x
      refine ⟨.inr i, y, fun _ v γ e => ?_⟩
      simp only [build, Model.val, h v γ e]

def Canonical (N : Type) [DecidableEq N] [Infinite N] (σ : Subst Γ Δ) : Prop :=
  ∀ ⦃A⦄ (x : Var Γ A), Exposed N (σ x)

theorem Canonical.fits {σ : Subst Γ Δ} (c : Canonical N σ) (δ : (model N).env Δ) :
    Fits σ ((model N).substEnv σ δ) := by
  intro A x
  rw [Model.var_substEnv]
  exact c x δ

/-- A predicate on substitutions closed under the elimination of a single symbolic variable. -/
def Splits (N : Type) [DecidableEq N] [Infinite N] (Q : ∀ ⦃Δ⦄, Subst Γ Δ → Prop) : Prop :=
  ∀ ⦃Δ A⦄ (σ : Subst Γ (A :: Δ)) (v : ValTm Δ A),
    (∀ ⦃B⦄ (u : ValTm (B :: Δ) A), Exposed N u → Q (σ.comp (Subst.wk.cons u))) →
    Q (σ.comp ((Subst.id Δ).cons v))

theorem eliminate (Q : ∀ ⦃Δ⦄, Subst Γ Δ → Prop) (step : Splits N Q)
    (base : ∀ ⦃Δ⦄ (σ : Subst Γ Δ), Canonical N σ → Q σ) : ∀ ⦃Δ⦄ (σ : Subst Γ Δ), Q σ := by
  induction Γ with
  | nil => exact fun _ σ => base σ (fun _ x => nomatch x)
  | cons A Γ ih =>
    let H : ∀ ⦃Δ⦄, Subst Γ Δ → Prop := fun Δ σ => ∀ v : ValTm Δ A, Exposed N v → Q (σ.cons v)
    have hb : ∀ ⦃Δ⦄ (σ : Subst Γ Δ), Canonical N σ → H σ := by
      intro Δ σ c v hv
      apply base
      intro B x
      cases x with
      | z => exact hv
      | s x => exact c x
    have hs : Splits N H := by
      intro Δ B σ v h w hw
      have aux := step (σ.cons w.wk) v (by
        intro C u hu
        rw [Subst.cons_comp, Tm.wk_subst_cons, Tm.subst_wk_eq]
        apply h u hu
        rintro ⟨δ, z⟩
        rw [Tm.wk, Model.val_ren, Model.renEnv_wk]
        exact Matches.ren (hw δ) Ren.wk)
      simpa only [Subst.cons_comp, Tm.wk_subst_cons, Tm.subst_id] using aux
    intro Δ σ
    let τ : Subst Γ Δ := fun _ x => σ (.s x)
    have e : σ = τ.cons (σ .z) := by funext B x; cases x <;> rfl
    rw [e]
    have h := step τ.lift (σ .z) (by
      intro B u hu
      rw [Subst.lift_comp_cons]
      exact ih H hs hb _ u hu)
    simpa only [Subst.lift_comp_cons, Subst.comp_id] using h

end SSA.ReturningRecords.Proofs
