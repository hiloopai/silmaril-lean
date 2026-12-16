module

public import Silmaril.SSA.ContextsComparison.Opaque.Defs

/-! # Decomposing a finite returning path through bind and least iteration

Generalizes the single-transition proof in ContextsComparison.Path to
arbitrary base actions. No path comparison is required of representatives.
-/

public section

namespace SSA.ContextsComparison.Opaque.Proofs

variable {Act : Type} {R : Act → Type} {W X Y : Type} {δ : W → (a : Act) → R a → W → Prop}

/-- A finite return following legal transitions. Internal to the P5 argument. -/
inductive Path (δ : W → (a : Act) → R a → W → Prop) : ℕ → W → Tree R X → W → X → Prop
  | ret (p : W) (x : X) : Path δ 0 p (Tree.ret x) p x
  | node {s t : W} {a : Act} {b : R a} {k : R a → Tree R X} {n q x} :
      δ s a b t → Path δ n t (k b) q x → Path δ (n + 1) s (Tree.node a k) q x

namespace Path

variable {p q u : W} {n m : ℕ} {x : X} {y : Y} {c : Tree R X} {d : X → Tree R Y}

theorem ne_bot (h : Path δ n p c q x) : c ≠ ⊥ := by
  cases h with
  | ret => exact Ne.symm (Tree.bot_ne_ret _)
  | node => exact Ne.symm (Tree.bot_ne_node _ _)

theorem of_ret (h : Path δ n p c q x) {z : X} (e : c = Tree.ret z) :
    q = p ∧ x = z ∧ n = 0 := by
  cases h with
  | ret => exact ⟨rfl, Tree.ret_inj e, rfl⟩
  | node => exact (Tree.ret_ne_node _ _ _ e.symm).elim

theorem of_zero (h : Path δ 0 p c q x) : c = Tree.ret x := by
  cases h
  rfl

theorem bind (h : Path δ n p c q x) (hd : Path δ m q (d x) u y) :
    Path δ (m + n) p (Tree.bind c d) u y := by
  induction h with
  | ret => simpa only [Tree.ret_bind, Nat.add_zero] using hd
  | node h _ ih => rw [Tree.bind_node]; exact .node h (ih hd)

theorem split {e : Tree R Y} (h : Path δ n p e u y) (he : Tree.bind c d = e) :
    ∃ i j q x, j + i = n ∧ Path δ i p c q x ∧ Path δ j q (d x) u y := by
  induction h generalizing c with
  | ret =>
    rcases Tree.cases c with rfl | ⟨z, rfl⟩ | ⟨l, k, rfl⟩
    · rw [Tree.bot_bind] at he
      exact (Tree.bot_ne_ret _ he).elim
    · rw [Tree.ret_bind] at he
      exact ⟨0, 0, _, z, rfl, .ret _ _, he.symm ▸ .ret _ _⟩
    · rw [Tree.bind_node] at he
      exact (Tree.ret_ne_node _ _ _ he.symm).elim
  | @node s t a b _ _ _ _ st h ih =>
    rcases Tree.cases c with rfl | ⟨z, rfl⟩ | ⟨l, k, rfl⟩
    · rw [Tree.bot_bind] at he
      exact (Tree.bot_ne_node _ _ he).elim
    · rw [Tree.ret_bind] at he
      exact ⟨0, _, _, z, rfl, .ret _ _, he.symm ▸ .node st h⟩
    · rw [Tree.bind_node] at he
      have ea := Tree.node_act_inj he
      subst l
      obtain ⟨i, j, q, z, eq, h₁, h₂⟩ := ih (congrFun (Tree.node_inj he) b)
      exact ⟨i + 1, j, q, z, congrArg Nat.succ eq, .node st h₁, h₂⟩

end Path

/-- A finite number of rounds, including returns to the back edge with no action. -/
inductive Rounds (δ : W → (a : Act) → R a → W → Prop) (c : X → Tree R (Y ⊕ X)) :
    ℕ → W → X → W → Y → Prop
  | done {n p q x y} : Path δ n p (c x) q (.inl y) → Rounds δ c n p x q y
  | more {i j p q u x z y} : Path δ i p (c x) q (.inr z) →
      Rounds δ c j q z u y → Rounds δ c (j + i) p x u y

namespace Rounds

variable {p q : W} {n : ℕ} {x z : X} {y : Y} {c : X → Tree R (Y ⊕ X)}

theorem prepend (hs : Tree.Silent c x z) (h : Rounds δ c n p z q y) :
    Rounds δ c n p x q y := by
  induction hs with
  | refl => exact h
  | step e _ ih => exact more (i := 0) (e.symm ▸ Path.ret _ _) (ih h)

theorem of_path (h : Path δ n p (Tree.dagger c x) q y) : Rounds δ c n p x q y := by
  induction n using Nat.strongRecOn generalizing p x with
  | ind n ih =>
    obtain ⟨z, hs, hn, e⟩ := Tree.dagger_ne_bot h.ne_bot
    apply prepend hs
    rw [e, Tree.dagger_fix] at h
    obtain ⟨i, j, u, w, eq, h₁, h₂⟩ := h.split rfl
    cases w with
    | inl v =>
      obtain ⟨rfl, rfl, rfl⟩ := h₂.of_ret rfl
      rw [← eq, Nat.zero_add]
      exact done h₁
    | inr v =>
      have hi : i ≠ 0 := fun e => hn v (e ▸ h₁).of_zero
      exact eq ▸ more h₁ (ih j (by omega) h₂)

end Rounds

end SSA.ContextsComparison.Opaque.Proofs
