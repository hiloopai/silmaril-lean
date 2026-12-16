module

public import Silmaril.SSA.ReturningRecords.Defs
public import Silmaril.SSA.Krishnaswami.Lab.Derived.Thms

/-! Match only the sum tags of an input, recursively through products.
A base expression stands for any value of its sort. -/

@[expose] public section
namespace SSA.ReturningRecords.Proofs

open Ref SSA.Std
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ Θ : Ctx sig} {A B : sig.Ty}

abbrev ValTm (Γ : Ctx sig) (A : sig.Ty) := Tm sig .pure Γ A

theorem Matches.before {v w : ValTm Γ A} {x : (model N).ty A}
    (h : Matches w x) (e : VEqv v w) : Matches v x := by
  cases A with
  | base | unit => trivial
  | zero => exact x.elim
  | prod =>
    obtain ⟨a, b, d, p, q⟩ := h
    exact ⟨a, b, e.trans d, p, q⟩
  | sum =>
    cases x <;> obtain ⟨a, d, p⟩ := h <;> exact ⟨a, e.trans d, p⟩

theorem Matches.ren {v : ValTm Γ A} {x : (model N).ty A} (h : Matches v x) (ρ : Ren Γ Δ) :
    Matches (v.ren ρ) x := by
  induction A with
  | base | unit => trivial
  | zero => exact x.elim
  | prod _ _ f g =>
    obtain ⟨a, b, d, p, q⟩ := h
    exact ⟨_, _, d.ren ρ, f p, g q⟩
  | sum _ _ f g =>
    cases x with
    | inl =>
      obtain ⟨a, d, p⟩ := h
      exact ⟨_, d.ren ρ, f p⟩
    | inr =>
      obtain ⟨b, d, q⟩ := h
      exact ⟨_, d.ren ρ, g q⟩

variable {γ : (model N).env Γ} {σ : Subst Γ Δ}

theorem Fits.cons (h : Fits σ γ) {v : ValTm Δ A} {x : (model N).ty A} (p : Matches v x) :
    Fits (σ.cons v) (γ, x) := by
  intro B y
  cases y with
  | z => exact p
  | s y => exact h y

theorem Fits.ren (h : Fits σ γ) (ρ : Ren Δ Θ) : Fits (σ.renR ρ) γ :=
  fun _ x => Matches.ren (h x) ρ

theorem Fits.result (h : Fits σ γ) {f : sig.EOp} (hf : f ≠ .ch) (x : (model N).ty (sig.etrg f)) :
    Fits (σ.lift (A := sig.etrg f)) (γ, x) := by
  refine Fits.cons (Fits.ren h Ren.wk) ?_
  cases f <;> first | exact (hf rfl).elim | trivial

theorem Fits.value (v : ValTm Γ A) (h : Fits σ γ) :
    Matches (v.subst σ) ((model N).val v γ) := by
  induction Γ, A, v using Tm.up.induct with
  | case1 _ _ x => simpa only [Tm.subst, Tm.up_pure, Model.val] using h x
  | case2 _ p _ _ => cases p <;> trivial
  | case4 => trivial
  | case5 _ _ _ _ _ a b => simp only [Model.val, Tm.subst]; exact ⟨_, _, .refl _, a h, b h⟩
  | case7 _ _ _ _ a => simp only [Model.val, Tm.subst]; exact ⟨_, .refl _, a h⟩
  | case8 _ _ _ _ a => simp only [Model.val, Tm.subst]; exact ⟨_, .refl _, a h⟩
  | case10 _ _ v _ => exact ((model N).val v γ).elim
  | case3 _ _ _ v w a b =>
    have e := VEqv.let_beta (v.subst σ) (w.subst σ.lift)
    rw [Tm.subst_lift_subst₁] at e
    simp only [Model.val, Tm.subst]
    exact Matches.before (b (Fits.cons h (a h))) e
  | case6 _ _ _ _ v w a b =>
    obtain ⟨x, y, e, p, q⟩ := a h
    have d := VEqv.pair_beta x y (w.subst σ.lift.lift)
    simp only [Tm.subst₂, Tm.subst_subst, Subst.lift_comp_cons, Subst.comp_id] at d
    simp only [Model.val, Tm.subst]
    exact Matches.before (b (Fits.cons (Fits.cons h p) q)) ((VEqv.letpair_congr e (.refl _)).trans d)
  | case9 _ _ _ _ v w u a b c =>
    have hv := a h
    simp only [Model.val, Tm.subst]
    cases z : (model N).val v γ with
    | inl =>
      rw [z] at hv
      obtain ⟨x, e, p⟩ := hv
      have d := VEqv.case_beta_l x (w.subst σ.lift) (u.subst σ.lift)
      rw [Tm.subst_lift_subst₁] at d
      exact Matches.before (b (Fits.cons h p)) ((VEqv.case_congr e (.refl _) (.refl _)).trans d)
    | inr =>
      rw [z] at hv
      obtain ⟨x, e, p⟩ := hv
      have d := VEqv.case_beta_r x (w.subst σ.lift) (u.subst σ.lift)
      rw [Tm.subst_lift_subst₁] at d
      exact Matches.before (c (Fits.cons h p)) ((VEqv.case_congr e (.refl _) (.refl _)).trans d)

end SSA.ReturningRecords.Proofs
