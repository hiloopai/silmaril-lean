module

public import Silmaril.SSA.AssertionSigma.Reachability.Defs

/-! # Finite exits and the open and closed loop rules -/

public section

namespace Silmaril.SSA.AssertionSigma.Proofs

open OmegaCompletePartialOrder

universe u

variable {X Y H : Type u} {f : X → Set (Y ⊕ X)} {Q : Set Y} {I : Set X}

theorem may_unfold (f : X → Set (Y ⊕ X)) (Q : Set Y) :
    may (runs f) Q = may f (exits Q (may (runs f) Q)) := by
  ext x
  constructor
  · rintro ⟨y, h, q⟩
    cases h with
    | done a => exact ⟨.inl y, a, q⟩
    | step a b => exact ⟨.inr _, a, y, b, q⟩
  · rintro ⟨y|z, a, b⟩
    · exact ⟨y, SSA.TypeModel.Reach.done a, b⟩
    · obtain ⟨y, hy, q⟩ := b
      exact ⟨y, SSA.TypeModel.Reach.step a hy, q⟩

theorem may_induct (h : may f (exits Q I) ⊆ I) : may (runs f) Q ⊆ I := by
  rintro x ⟨y, a, q⟩
  induction a with
  | done a => exact h ⟨_, a, q⟩
  | step a _ ih => exact h ⟨_, a, ih q⟩

/-- An invariant is sufficient for liberal partial correctness. -/
theorem liberal_invariant (h : I ⊆ liberal f (exits Q I)) : I ⊆ liberal (runs f) Q := by
  intro x i y a
  induction a with
  | done a => exact h i a
  | step a _ ih => exact ih (h i a)

theorem liberal_unfold (f : X → Set (Y ⊕ X)) (Q : Set Y) :
    liberal (runs f) Q = liberal f (exits Q (liberal (runs f) Q)) := by
  ext x
  constructor
  · rintro h (y|z) a
    · exact h (SSA.TypeModel.Reach.done a)
    · exact fun _ b => h (SSA.TypeModel.Reach.step a b)
  · intro h y a
    cases a with
    | done a => exact h a
    | step a b => exact h a b

/-- A well-founded decrease on one successful or continuing choice gives may termination. -/
theorem may_variant {lt : X → X → Prop} (wf : WellFounded lt)
    (h : ∀ x ∈ I, x ∈ may f (exits Q {z | z ∈ I ∧ lt z x})) :
    I ⊆ may (runs f) Q := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro i
    rw [may_unfold]
    obtain ⟨y|z, a, b⟩ := h x i
    · exact ⟨.inl y, a, b⟩
    · exact ⟨.inr z, a, ih z b.2 b.1⟩

variable {A : Tests H} [ChainClosed A]

theorem act_cont (r : H → Set (X × H)) (hr : Observable A (exitTests X A) r) :
    ωScottContinuous (act r hr) := by
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨fun _ _ e _ ⟨p, a, q⟩ => ⟨p, a, e p.1 q⟩, ?_⟩
  intro c
  apply Subtype.ext
  ext h
  change (∃ p ∈ r h, p.2 ∈ ⋃ n, (c n p.1).val) ↔ h ∈ ⋃ n, may r (post (c n))
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨p, a, n, q⟩ => ⟨n, p, a, q⟩, fun ⟨n, p, a, q⟩ => ⟨p, a, n, q⟩⟩

/-- The continuous semantics records exactly the finite exits of the given relation. -/
theorem loop_reach (b : X → Transformer (Answer A) (Y ⊕ X)) (r : X → H → Set ((Y ⊕ X) × H))
    (rep : ∀ x k, (b x k).val = may (r x) (post k)) (k : Y → Answer A) :
    post (loop b k) = may (runs (transitions r)) (post k) := by
  have step (v : X → Answer A) : post (unfold b k v) =
      may (transitions r) (exits (post k) (post v)) := by
    ext ⟨x, h⟩
    change h ∈ (b x (Sum.elim k v)).val ↔ _
    rw [rep]
    constructor
    · rintro ⟨⟨y|z, h'⟩, a, q⟩
      · exact ⟨.inl (y, h'), a, q⟩
      · exact ⟨.inr (z, h'), a, q⟩
    · rintro ⟨⟨y, h'⟩|⟨z, h'⟩, a, q⟩
      · exact ⟨(.inl y, h'), a, q⟩
      · exact ⟨(.inr z, h'), a, q⟩
  apply Set.Subset.antisymm
  · obtain ⟨c, zero, succ, e⟩ := loop_approx b k
    have aux (n : ℕ) : post (c n) ⊆ may (runs (transitions r)) (post k) := by
      induction n with
      | zero => rw [zero]; exact fun _ h => h.elim
      | succ n ih =>
        rw [succ, step, may_unfold]
        rintro p ⟨y|z, a, q⟩
        · exact ⟨.inl y, a, q⟩
        · exact ⟨.inr z, a, ih q⟩
    rw [e]
    rintro ⟨x, h⟩ a
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (show h ∈ ⋃ n, (c n x).val from a)
    exact aux n hn
  · apply may_induct
    rw [← step, loop_fix]

end Silmaril.SSA.AssertionSigma.Proofs
