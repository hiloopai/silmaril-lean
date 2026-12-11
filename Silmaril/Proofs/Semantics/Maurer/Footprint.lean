module

public import Silmaril.Semantics.Maurer.Defs

public section

namespace Silmaril.Proofs.Semantics.Maurer

open Silmaril.Semantics.Maurer

variable {M M' B : Type} {op op₁ op₂ : Op M B} {I O I₁ O₁ I₂ O₂ : Set M}

theorem output_subset (h : RespectsFootprint op I O) : OutputRegion op ⊆ O := by
  rintro m ⟨s, changed⟩
  exact by_contradiction fun outside => changed (h.frame s m outside)

theorem input_subset (h : RespectsFootprint op I O) : InputRegion op ⊆ I := by
  rintro m ⟨s, t, agree, y, hy, changed⟩
  by_contra outside
  exact changed (h.depends (fun x hx => agree x (fun eq => outside (eq ▸ hx)))
    y (output_subset h hy))

theorem commute (h₁ : RespectsFootprint op₁ I₁ O₁) (h₂ : RespectsFootprint op₂ I₂ O₂)
    (outputs : Disjoint O₁ O₂) (no₁₂ : Disjoint O₁ I₂) (no₂₁ : Disjoint O₂ I₁) :
    op₁ ∘ op₂ = op₂ ∘ op₁ := by
  funext s m
  change op₁ (op₂ s) m = op₂ (op₁ s) m
  by_cases hm₁ : m ∈ O₁
  · rw [h₂.frame _ _ (fun hm₂ => Set.disjoint_left.mp outputs hm₁ hm₂)]
    exact h₁.depends (fun x hx => h₂.frame s x (fun ho => Set.disjoint_left.mp no₂₁ ho hx)) m hm₁
  · rw [h₁.frame _ _ hm₁]
    by_cases hm₂ : m ∈ O₂
    · exact (h₂.depends (fun x hx => h₁.frame s x (fun ho => Set.disjoint_left.mp no₁₂ ho hx))
        m hm₂).symm
    · rw [h₂.frame _ _ hm₂, h₂.frame _ _ hm₂, h₁.frame _ _ hm₁]

theorem reindex_output (e : M ≃ M') (op : Op M B) :
    OutputRegion (reindexOp e op) = e '' OutputRegion op := by
  ext m
  constructor
  · rintro ⟨s, changed⟩
    refine ⟨e.symm m, ⟨reindexState e.symm s, ?_⟩, e.apply_symm_apply m⟩
    simpa [reindexOp, reindexState, Function.comp_def] using changed
  · rintro ⟨m, ⟨s, changed⟩, rfl⟩
    refine ⟨reindexState e s, ?_⟩
    simpa [reindexOp, reindexState, Function.comp_def] using changed

theorem reindex_input (e : M ≃ M') (op : Op M B) :
    InputRegion (reindexOp e op) = e '' InputRegion op := by
  ext m
  constructor
  · rintro ⟨s, t, agree, y, hy, changed⟩
    rw [reindex_output] at hy
    rcases hy with ⟨y, hy, rfl⟩
    refine ⟨e.symm m, ⟨reindexState e.symm s, reindexState e.symm t, ?_, y, hy, ?_⟩,
      e.apply_symm_apply m⟩
    · intro x hx
      exact agree (e x) (fun eq => hx (e.injective (eq.trans (e.apply_symm_apply m).symm)))
    · simpa [reindexOp, reindexState, Function.comp_def] using changed
  · rintro ⟨m, ⟨s, t, agree, y, hy, changed⟩, rfl⟩
    refine ⟨reindexState e s, reindexState e t, ?_, e y, ?_, ?_⟩
    · intro x hx
      exact agree (e.symm x) (fun eq => hx (by simpa using congrArg e eq))
    · rw [reindex_output]
      exact ⟨y, hy, rfl⟩
    · simpa [reindexOp, reindexState, Function.comp_def] using changed

theorem reindex_run (e : M ≃ M') (ops : List (Op M B)) (s : State M B) :
    run (ops.map (reindexOp e)) (reindexState e s) = reindexState e (run ops s) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [run, List.map_cons, List.foldl_cons]
    rw [show reindexOp e op (reindexState e s) = reindexState e (op s) by
      simp [reindexOp, reindexState, Function.comp_def]]
    exact ih (op s)

theorem store_footprint {Reg Handle : Type} [DecidableEq Reg] [DecidableEq Handle]
    (h : Handle) (offset : State (Cell Reg Handle) B → Nat)
    (value : State (Cell Reg Handle) B → B) (I : Set (Cell Reg Handle))
    (hoff : ∀ ⦃s t⦄, AgreesOn s t I → offset s = offset t)
    (hval : ∀ ⦃s t⦄, AgreesOn s t I → value s = value t) :
    RespectsFootprint (store h offset value) (I ∪ Cell.handleRegion h) (Cell.handleRegion h) := by
  constructor
  · intro s c outside
    exact ite_eq_right fun eq => outside ⟨offset s, eq⟩
  · intro s t agree c hc
    have hi : AgreesOn s t I := fun x hx => agree x (Or.inl hx)
    simp only [store, hoff hi, hval hi, agree c (Or.inr hc)]

end Silmaril.Proofs.Semantics.Maurer
