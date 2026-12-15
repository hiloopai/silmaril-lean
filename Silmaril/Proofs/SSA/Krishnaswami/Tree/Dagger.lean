module

public import Silmaril.SSA.Krishnaswami.Tree.Dagger.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Dagger.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open OmegaCompletePartialOrder Dom

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

theorem proof_dagF_cont (c : X → Tree R (Y ⊕ X)) : ωScottContinuous (dagF c) := by
  refine ωScottContinuous.of_apply₂ fun x => ?_
  refine ((contMonad R).bind_cont_right (c x)).comp (ωScottContinuous.of_apply₂ fun z => ?_)
  cases z with
  | inl y => exact ωScottContinuous.const
  | inr x' => exact ωScottContinuous.apply x'

theorem proof_dagger_fix (c : X → Tree R (Y ⊕ X)) (x : X) :
    dagger c x = bind (c x) (Sum.elim ret (dagger c)) :=
  (congrFun (lfp_fix (proof_dagF_cont c)) x).symm

theorem proof_dagger_le (c : X → Tree R (Y ⊕ X)) {φ : X → Tree R Y} (h : ∀ x, dagF c φ x ≤ φ x) :
    ∀ x, dagger c x ≤ φ x :=
  lfp_le (proof_dagF_cont c).monotone h

theorem proof_dagger_of_silent_step {c : X → Tree R (Y ⊕ X)} {x x₁ : X}
    (h : c x = ret (Sum.inr x₁)) : dagger c x = dagger c x₁ := by
  rw [proof_dagger_fix, h, ret_bind]
  rfl

theorem proof_dagger_of_silent {c : X → Tree R (Y ⊕ X)} {x x' : X} (h : Silent c x x') :
    dagger c x = dagger c x' := by
  induction h with
  | refl x => rfl
  | step h _ ih => rw [proof_dagger_of_silent_step h, ih]

open Classical in
theorem proof_dagger_ne_bot {c : X → Tree R (Y ⊕ X)} {x : X} (h : dagger c x ≠ ⊥) :
    ∃ x', Silent c x x' ∧ (∀ x'', c x' ≠ ret (Sum.inr x'')) ∧ dagger c x = dagger c x' := by
  let good : X → Prop := fun x => ∃ x', Silent c x x' ∧ ∀ x'', c x' ≠ ret (Sum.inr x'')
  let φ : X → Tree R Y := fun x => if good x then dagger c x else ⊥
  have hφ : ∀ x, φ x ≤ dagger c x := fun x => by
    by_cases hg : good x
    · simp [φ, hg]
    · simp [φ, hg]
  have hpre : ∀ x, dagF c φ x ≤ φ x := by
    intro x
    by_cases hx : ∃ x₁, c x = ret (Sum.inr x₁)
    · obtain ⟨x₁, hx₁⟩ := hx
      have hiff : good x ↔ good x₁ := by
        constructor
        · rintro ⟨x', hs, ht⟩
          cases hs with
          | refl => exact (ht x₁ hx₁).elim
          | step h1 h2 =>
            have : x₁ = _ := Sum.inr.inj (ret_inj (hx₁.symm.trans h1))
            exact ⟨x', this ▸ h2, ht⟩
        · rintro ⟨x', hs, ht⟩
          exact ⟨x', Silent.step hx₁ hs, ht⟩
      have e : dagF c φ x = φ x₁ := by
        simp only [dagF, hx₁, ret_bind, Sum.elim_inr]
      rw [e]
      apply le_of_eq
      by_cases hg : good x₁
      · simp only [φ, ite_eq_left hg, ite_eq_left (hiff.2 hg)]
        exact (proof_dagger_of_silent_step hx₁).symm
      · simp only [φ, ite_eq_right hg, ite_eq_right (mt hiff.1 hg)]
    · have hg : good x := ⟨x, Silent.refl x, fun x'' hx'' => hx ⟨x'', hx''⟩⟩
      have e : φ x = dagger c x := by simp only [φ, ite_eq_left hg]
      rw [e, proof_dagger_fix]
      apply bind_mono_right
      intro z
      cases z with
      | inl y => exact le_rfl
      | inr x' => exact hφ x'
  have hle := proof_dagger_le c hpre x
  by_cases hg : good x
  · obtain ⟨x', hs, ht⟩ := hg
    exact ⟨x', hs, ht, proof_dagger_of_silent hs⟩
  · have e : φ x = ⊥ := by simp only [φ, ite_eq_right hg]
    rw [e] at hle
    exact (h (le_bot_iff.1 hle)).elim

end Tree

end SSA
