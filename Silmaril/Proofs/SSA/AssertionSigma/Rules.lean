module

public import Silmaril.SSA.AssertionSigma.Reachability.Thms

/-! # Semantic relative completeness of the two loop rules -/

public section

namespace Silmaril.SSA.AssertionSigma.Proofs

universe u

variable {X Y : Type u} {f : X → Set (Y ⊕ X)} {Q : Set Y} {P : Set X}
variable {A : Tests X} {B : Tests Y}

/-- Liberal validity has a closed invariant whenever failure is observable. -/
theorem liberal_iff_invariant (hr : Observable A B (runs f)) (q : Qᶜ ∈ B) :
    P ⊆ liberal (runs f) Q ↔ ∃ I : Set X, Iᶜ ∈ A ∧ P ⊆ I ∧ I ⊆ liberal f (exits Q I) := by
  exact ⟨fun h => ⟨_, hr.closed q, h, (liberal_unfold _ _).subset⟩,
    fun ⟨_, _, h, inv⟩ => h.trans (liberal_invariant inv)⟩

private def bounded (f : X → Set (Y ⊕ X)) (Q : Set Y) : ℕ → Set X
  | 0 => ∅
  | n + 1 => may f (exits Q (bounded f Q n))

private theorem success_iff {x : X} : x ∈ may (runs f) Q ↔ ∃ n, x ∈ bounded f Q n := by
  constructor
  · rintro ⟨y, a, q⟩
    induction a with
    | done d => exact ⟨1, _, d, q⟩
    | step s _ ih =>
      obtain ⟨n, b⟩ := ih q
      exact ⟨n + 1, _, s, b⟩
  · rintro ⟨n, a⟩
    induction n generalizing x with
    | zero => exact a.elim
    | succ _ ih =>
      rw [may_unfold]
      obtain ⟨y|z, h, k⟩ := a
      · exact ⟨.inl y, h, k⟩
      · exact ⟨.inr z, h, ih k⟩

/-- On successful inputs choose the length of a shortest successful run. -/
private theorem exists_rank (f : X → Set (Y ⊕ X)) (Q : Set Y) :
    ∃ d : X → ℕ, ∀ x ∈ may (runs f) Q,
      x ∈ may f (exits Q {z | z ∈ may (runs f) Q ∧ d z < d x}) := by
  classical
  let d := fun x => if h : ∃ n, x ∈ bounded f Q n then Nat.find h else 0
  refine ⟨d, fun x p => ?_⟩
  have ex := success_iff.mp p
  have a : x ∈ bounded f Q (d x) := by
    simp only [d, dite_eq_left ex]
    exact Nat.find_spec ex
  cases e : d x with
  | zero => rw [e] at a; exact a.elim
  | succ n =>
    rw [e] at a
    obtain ⟨y|z, h, b⟩ := a
    · exact ⟨.inl y, h, b⟩
    · have ez : ∃ k, z ∈ bounded f Q k := ⟨n, b⟩
      have le : d z ≤ n := by
        simp only [d, dite_eq_left ez]
        exact Nat.find_min' ez b
      exact ⟨.inr z, h, success_iff.mpr ez, Nat.lt_succ_of_le le⟩

/-- May validity admits an open invariant and a natural-number variant.
The rank is semantic. It need not be computable or definable in an assertion language. -/
theorem may_iff_variant (hr : Observable A B (runs f)) (q : Q ∈ B) :
    P ⊆ may (runs f) Q ↔ ∃ I ∈ A, ∃ d : X → ℕ, P ⊆ I ∧
      ∀ x ∈ I, x ∈ may f (exits Q {z | z ∈ I ∧ d z < d x}) := by
  constructor
  · intro h
    obtain ⟨d, a⟩ := exists_rank f Q
    exact ⟨_, hr Q q, d, h, a⟩
  · rintro ⟨_, _, d, h, inv⟩
    exact h.trans (may_variant (measure d).wf inv)

/-- Invariance without descent, even for a deterministic total body,
does not establish termination of the loop. -/
theorem invariant_without_exit :
    ∃ f : Unit → Set (Unit ⊕ Unit),
      (∀ x, ∃ y, f x = {y}) ∧ Set.univ ⊆ liberal f (exits Set.univ Set.univ) ∧
        may (runs f) Set.univ = ∅ := by
  let f : Unit → Set (Unit ⊕ Unit) := fun _ => {.inr ()}
  refine ⟨f, fun _ => ⟨_, rfl⟩, ?_, Set.eq_empty_of_subset_empty (may_induct ?_)⟩
  · rintro _ _ _ rfl
    trivial
  · rintro _ ⟨_, rfl, h⟩
    exact h

end Silmaril.SSA.AssertionSigma.Proofs
