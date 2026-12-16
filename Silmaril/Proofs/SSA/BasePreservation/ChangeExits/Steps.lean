module

public import Silmaril.Proofs.SSA.BasePreservation.ChangeExits.Region

/-! Reindex disjoint changes under ghost variables and operational binders. -/

public section
namespace SSA.BasePreservation.ChangeExits.Proofs

open Ref SSA.Std BaseStructure Escape Conservativity.Sequential RootBeta
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {r t : RTm (model N) Γ l .reg}

private theorem value_subst (h : ValueStep r t) (σ : Subst Γ Δ) : ValueStep (r.subst σ) (t.subst σ) := by
  cases h with
  | arrow => rw [subst_subst₁]; exact .arrow _ _
  | value c a =>
    cases c with
    | let_ => rw [subst_subst₁]; exact .value (.let_ _ _) trivial
    | prod => rw [subst_subst₂]; exact .value (.prod _ _ _) trivial
    | inl => rw [subst_subst₁]; exact .value (.inl _ _ _) trivial
    | inr => rw [subst_subst₁]; exact .value (.inr _ _ _) trivial
    | slet => exact a.elim

private theorem allocation_subst {v : Tm sig .pure Γ (sig.esrc .alloc)} {a b : RTm (model N) (Addr :: Γ) l .reg}
    (h : Allocation v a b) (σ : Subst Γ Δ) : Allocation (v.subst σ) (a.subst σ.lift) (b.subst σ.lift) := by
  intro Θ τ
  have e := h (σ.comp τ)
  rw [← subst_subst, ← subst_subst] at e
  exact e

theorem edit_subst (c : Edit r t) (σ : Subst Γ Δ) : Edit (r.subst σ) (t.subst σ) := by
  induction c generalizing Δ with
  | same => exact .same _
  | contract a => exact .contract (value_subst a σ)
  | expand a =>
    have h := value_subst a σ
    rw [← embed_subst] at h ⊢
    exact .expand h
  | discard r h => rw [RTm.subst, h, subst_wk]; exact .discard _ rfl
  | unit => rw [subst_subst₁]; exact .unit _ _
  | alloc _ a _ h => exact .alloc _ (allocation_subst a σ) (h _)
  | pick _ h => exact .pick (h _)
  | slet _ _ h => exact .slet _ (h _)
  | let_ _ _ h => exact .let_ _ (h _)
  | letpair _ _ h => exact .letpair _ (h _)
  | case _ _ _ h i => exact .case _ (h _) (i _)
  | op _ a _ h => exact .op _ a (h _)
  | inhale _ _ h => exact .inhale _ (h _)
  | exhale _ _ h => exact .exhale _ (h _)
  | observe _ _ h => exact .observe _ (h _)
  | new _ h => exact .new (h _)

theorem generate (h : Generation.Generate r t) : Edit r t := by
  induction h with
  | same => exact .same _
  | _ => rule_by_tag SSA.BasePreservation.ChangeExits.Edit <;> assumption

end SSA.BasePreservation.ChangeExits.Proofs
