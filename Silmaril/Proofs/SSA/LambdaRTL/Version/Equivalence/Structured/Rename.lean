module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured.Defs

public section

namespace Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured

open Silmaril.Elgot Silmaril.SSA.LambdaRTL
open Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured

universe v w
variable {V W L : Type w} {F : Type v} [DecidableEq V] [DecidableEq W] (f : V → W)

private theorem val_image (a : Val V) : (a.rename f).fv = a.fv.image f := by
  induction a <;> simp [Val.rename, Val.fv, Finset.image_union, *]

private theorem op_image (o : Op V F) : (o.rename f).fv = o.fv.image f := by
  cases o <;> exact val_image f _

variable {S : Finset V} (inj : Set.InjOn f S)

include inj in
private theorem scope (r : Loop.Region V L F) (hr : (skeleton r).vars ⊆ S)
    (Γ : Finset V) (hΓ : Γ ⊆ S) (h : r.IsSSA Γ) : (rename f r).IsSSA (Γ.image f) := by
  have fresh (Δ : Finset V) (sub : Δ ⊆ S) (x : V) (hx : x ∈ S) (new : x ∉ Δ) : f x ∉ Δ.image f := by
    rintro mem
    obtain ⟨y, hy, eq⟩ := Finset.mem_image.mp mem
    exact new (inj (sub hy) hx eq ▸ hy)
  induction r generalizing Γ with
  | br ℓ a =>
    simp only [rename, Loop.Region.IsSSA, val_image]
    exact Finset.image_mono f h
  | let1 x o r ih =>
    simp only [skeleton, Region.vars, Finset.insert_subset_iff, Finset.union_subset_iff] at hr
    simp only [rename, Loop.Region.IsSSA, op_image, ← Finset.image_insert]
    exact ⟨Finset.image_mono f h.1, fresh Γ hΓ x hr.1 h.2.1,
      ih hr.2.2 _ (Finset.insert_subset hr.1 hΓ) h.2.2⟩
  | let2 x y o r ih =>
    simp only [skeleton, Region.vars, Finset.insert_subset_iff, Finset.union_subset_iff] at hr
    simp only [rename, Loop.Region.IsSSA, op_image, ← Finset.image_insert]
    exact ⟨Finset.image_mono f h.1, fresh Γ hΓ x hr.1 h.2.1, fresh Γ hΓ y hr.2.1 h.2.2.1,
      fun eq => h.2.2.2.1 (inj hr.1 hr.2.1 eq),
      ih hr.2.2.2 _ (Finset.insert_subset hr.2.1 (Finset.insert_subset hr.1 hΓ)) h.2.2.2.2⟩
  | case o x r y s ir is =>
    simp only [skeleton, Region.vars, Finset.insert_subset_iff, Finset.union_subset_iff] at hr
    simp only [rename, Loop.Region.IsSSA, op_image, ← Finset.image_insert]
    exact ⟨Finset.image_mono f h.1, fresh Γ hΓ x hr.1 h.2.1, fresh Γ hΓ y hr.2.1 h.2.2.1,
      ir hr.2.2.1.2 _ (Finset.insert_subset hr.1 hΓ) h.2.2.2.1,
      is hr.2.2.2 _ (Finset.insert_subset hr.2.1 hΓ) h.2.2.2.2⟩
  | join r ℓ x t ir it | loop r ℓ x t ir it =>
    simp only [skeleton, Region.vars, Finset.insert_subset_iff, Finset.union_subset_iff] at hr
    simp only [rename, Loop.Region.IsSSA, ← Finset.image_insert]
    exact ⟨ir hr.2.1 Γ hΓ h.1, fresh Γ hΓ x hr.1 h.2.1,
      it hr.2.2 _ (Finset.insert_subset hr.1 hΓ) h.2.2⟩

variable {M : Type w → Type w} {α : Type w} (m : Model F M α)

omit [DecidableEq W] in
private theorem read (ρ : W → α) (σ : V → α) (h : ∀ z ∈ S, ρ (f z) = σ z)
    (a : Val V) (sub : a.fv ⊆ S) : (a.rename f).eval m ρ = a.eval m σ := by
  induction a with
  | var x => exact h x (sub (by simp [Val.fv]))
  | unit => rfl
  | pair a b ia ib =>
    obtain ⟨ha, hb⟩ := Finset.union_subset_iff.mp sub
    exact congrArg₂ m.pair (ia ha) (ib hb)

variable [DecidableEq L] [Monad M] [Iterate M]

include inj in
private theorem eval (r : Loop.Region V L F) (sub : (skeleton r).vars ⊆ S) (ρ : W → α)
    (σ : V → α) (h : ∀ z ∈ S, ρ (f z) = σ z) : (rename f r).evalSSA m ρ = r.evalSSA m σ := by
  have op (u : W → α) (v : V → α) (a : ∀ z ∈ S, u (f z) = v z) (o : Op V F) (ho : o.fv ⊆ S) :
      (o.rename f).eval m u = o.eval m v := by
    cases o <;> simp only [Op.rename, Op.eval, Op.fv] at ho ⊢ <;> rw [read f m u v a _ ho]
  have set (u : W → α) (v : V → α) (a : ∀ z ∈ S, u (f z) = v z) (x : V) (hx : x ∈ S) (b : α) :
      ∀ z ∈ S, upd u (f x) b (f z) = upd v x b z := by
    intro z hz
    by_cases e : z = x
    · simp [upd, e]
    · have ne : f z ≠ f x := fun eq => e (inj hz hx eq)
      simp [upd, ne, e, a z hz]
  induction r generalizing ρ σ with
  | br ℓ a => simp only [rename, Loop.Region.evalSSA, read f m ρ σ h a sub]
  | let1 x o r ih =>
    simp only [skeleton, Region.vars, Finset.insert_subset_iff, Finset.union_subset_iff] at sub
    simp only [rename, Loop.Region.evalSSA, op ρ σ h o sub.2.1]
    exact bind_congr fun b => ih sub.2.2 _ _ (set _ _ h x sub.1 b)
  | let2 x y o r ih =>
    simp only [skeleton, Region.vars, Finset.insert_subset_iff, Finset.union_subset_iff] at sub
    simp only [rename, Loop.Region.evalSSA, op ρ σ h o sub.2.2.1]
    exact bind_congr fun b => ih sub.2.2.2 _ _ (set _ _ (set _ _ h x sub.1 b.1) y sub.2.1 b.2)
  | case o x r y s ir is =>
    simp only [skeleton, Region.vars, Finset.insert_subset_iff, Finset.union_subset_iff] at sub
    simp only [rename, Loop.Region.evalSSA, op ρ σ h o sub.2.2.1.1]
    refine bind_congr fun b => ?_
    cases b
    · exact ir sub.2.2.1.2 _ _ (set _ _ h x sub.1 _)
    · exact is sub.2.2.2 _ _ (set _ _ h y sub.2.1 _)
  | join r ℓ x t ir it | loop r ℓ x t ir it =>
    simp only [skeleton, Region.vars, Finset.insert_subset_iff, Finset.union_subset_iff] at sub
    have body (a : α) := it sub.2.2 _ _ (set _ _ h x sub.1 a)
    simp only [rename, Loop.Region.evalSSA, ir sub.2.1 ρ σ h, body]

include inj in
theorem rename_evalObs [LawfulMonad M] [LawfulElgotMonad M] (r : Loop.Region V L F)
    (sub : (skeleton r).vars ⊆ S) (Γ : Finset V) (hΓ : Γ ⊆ S) (h : r.IsSSA Γ) (ρ : W → α) :
    (rename f r).evalObs m ρ = r.evalSSA m (ρ ∘ f) := by
  rw [Loop.Region.evalObs_eq_evalSSA_of_isSSA m (scope f inj r sub Γ hΓ h)]
  exact eval f inj m r sub ρ _ (fun _ _ => rfl)

end Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured
