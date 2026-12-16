module

public import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms

/-! Finite-depth approximations of the pinned action trees. -/

@[expose] public section
namespace SSA.FiniteExchange

open Nom Machine SepAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

open Classical in
noncomputable def cut : ℕ → Tree S.R X → Tree S.R X
  | 0, _ => ⊥
  | n + 1, c =>
    if h : ∃ a κ, c = Tree.node a κ then
      Tree.node h.choose (fun x => cut n (h.choose_spec.choose x))
    else c

@[simp] theorem cut_zero (c : Tree S.R X) : cut 0 c = ⊥ := rfl

@[simp] theorem cut_bot (n : ℕ) : cut n (⊥ : Tree S.R X) = ⊥ := by
  cases n <;> simp [cut, Tree.bot_ne_node]

@[simp] theorem cut_ret (n : ℕ) (x : X) : cut (n + 1) (Tree.ret x : Tree S.R X) = Tree.ret x := by
  simp [cut, Tree.ret_ne_node]

private theorem same_node {a b : S.Act} {f : S.R a → Tree S.R X} {g : S.R b → Tree S.R X}
    (e : Tree.node a f = Tree.node b g) (k : Tree S.R X → Tree S.R X) :
    Tree.node a (fun x => k (f x)) = Tree.node b (fun x => k (g x)) := by
  obtain rfl := Tree.node_act_inj e
  rw [Tree.node_inj e]

@[simp] theorem cut_node (n : ℕ) (a : S.Act) (κ : S.R a → Tree S.R X) :
    cut (n + 1) (Tree.node a κ) = Tree.node a (fun x => cut n (κ x)) := by
  have h : ∃ b f, Tree.node a κ = Tree.node b f := ⟨a, κ, rfl⟩
  rw [cut, dite_eq_left h]
  exact same_node h.choose_spec.choose_spec.symm _

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem cut_smul (π : FinPerm 𝔸) (n : ℕ) (c : Tree S.R X) : π • cut n c = cut n (π • c) := by
  induction n generalizing c with
  | zero => simp only [cut_zero, Tree.smul_bot]
  | succ n ih =>
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, f, rfl⟩
    · simp only [cut_bot, Tree.smul_bot]
    · simp only [cut_ret, Tree.smul_ret]
    · simp only [cut_node, Tree.smul_node, ih]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem cut_support {D : Set 𝔸} {c : Tree S.R X} (h : Supports D c) (n : ℕ) : Supports D (cut n c) :=
  fun π f => by rw [cut_smul, h π f]

end SSA.FiniteExchange
