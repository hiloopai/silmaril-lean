module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Path

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

variable {Act X Y : Type} {R : Act → Type} {p : Selector R}
    {c : X → Tree R (Y ⊕ X)} {i j k : ℕ} {x x' x'' : X} {y : Y}

inductive Reach (p : Selector R) (c : X → Tree R (Y ⊕ X)) : X → ℕ → X → ℕ → Prop
  | refl (x : X) (i : ℕ) : Reach p c x i x i
  | step {x z z' : X} {i j k : ℕ} : Path p (c x) i (some (.inr z)) j → Reach p c z j z' k →
      Reach p c x i z' k

theorem Reach.trans (h : Reach p c x i x' j) (h' : Reach p c x' j x'' k) :
    Reach p c x i x'' k := by
  induction h with
  | refl => exact h'
  | step h _ ih => exact .step h (ih h')

theorem silent (h : Tree.Silent c x x') : Reach p c x i x' i := by
  induction h with
  | refl => exact .refl ..
  | step h _ ih => exact .step (by rw [h]; exact .ret ..) ih

theorem transport (h : Reach p c x i x' j) {v} :
    Path p (Tree.dagger c x) i v k ↔ Path p (Tree.dagger c x') j v k := by
  induction h with
  | refl => rfl
  | step q _ ih => rw [Tree.dagger_fix, after q]; exact ih

theorem loop_exits : Path p (Tree.dagger c x) i (some y) k ↔
    ∃ z j, Reach p c x i z j ∧ Path p (c z) j (some (.inl y)) k := by
  constructor
  · intro q
    generalize h : k - i = n
    induction n using Nat.strong_induction_on generalizing x i with
    | ind n ih =>
      have ne : Tree.dagger c x ≠ ⊥ := fun he => by rw [he, bot_iff] at q; cases q.1
      obtain ⟨z, s, last, he⟩ := Tree.dagger_ne_bot ne
      rw [he, Tree.dagger_fix, bind_exits] at q
      obtain ⟨a | b, j, q, tail⟩ := q
      · obtain ⟨hy, rfl⟩ := ret_iff.mp tail
        obtain rfl := Option.some.inj hy
        exact ⟨z, i, silent s, q⟩
      · have lt := charged q (last b)
        have le := mono tail
        obtain ⟨w, t, r, out⟩ := ih (k - j) (by omega) tail rfl
        exact ⟨w, t, (silent s).trans (.step q r), out⟩
  · rintro ⟨z, j, r, q⟩
    rw [transport r, Tree.dagger_fix, after q]
    exact .ret ..

/-- All reachable rounds lead to another round or to bottom,
and only a bounded number of actions can occur between rounds. -/
theorem loop_stops : Stops p (Tree.dagger c x) i ↔
    (∀ z j, Reach p c x i z j → Stops p (c z) j ∨ ∃ w t, Path p (c z) j (some (.inr w)) t) ∧
    (∃ k, ∀ z j, Reach p c x i z j → j ≤ k) := by
  constructor
  · rintro ⟨k, h⟩
    refine ⟨?_, k, fun z j r => mono ((transport r).mp h)⟩
    intro z j r
    have hz := (transport r).mp h
    rw [Tree.dagger_fix, bind_iff] at hz
    rcases hz with ⟨q, _⟩ | ⟨a | b, t, q, h'⟩
    · exact .inl ⟨k, q⟩
    · cases (ret_iff.mp h').1
    · exact .inr ⟨b, t, q⟩
  · rintro ⟨localStep, k, bound⟩
    suffices ∀ n z j, Reach p c x i z j → k - j = n → Stops p (Tree.dagger c z) j from
      this _ _ _ (.refl ..) rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z j r he
      by_cases bot : Tree.dagger c z = ⊥
      · rw [bot]; exact ⟨_, .bot j⟩
      obtain ⟨a, s, last, eq⟩ := Tree.dagger_ne_bot bot
      have ra := r.trans (silent s)
      rw [eq, Tree.dagger_fix, bind_stops]
      rcases localStep a j ra with dry | ⟨b, t, q⟩
      · exact .inl dry
      · have rb := ra.trans (.step q (.refl ..))
        have le := bound b t rb
        have lt := charged q (last b)
        exact .inr ⟨_, t, q, ih (k - t) (by omega) b t rb rfl⟩

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
