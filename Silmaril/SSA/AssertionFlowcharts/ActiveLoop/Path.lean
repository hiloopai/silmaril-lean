module

public import Silmaril.SSA.Krishnaswami.Tree.Dagger.Thms

/-!
# Finite observations of Neel Krishnaswami's trees

An auxiliary interpretation for proving **non-derivability**. The
natural number increases at every action node. It also supplies a
freshness bound when we select actual machine steps.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop

open _root_.SSA

variable {Act X : Type} {R : Act → Type}

/-- A deterministic choice of a child and an extra clock increment. -/
abbrev Selector (R : Act → Type) := (a : Act) → ℕ → Option (R a × ℕ)

/-- A finite selected path. The two possible leaves are an exit or
the tree bottom. Infinite action paths have neither leaf. -/
inductive Path (p : Selector R) : Tree R X → ℕ → Option X → ℕ → Prop
  | ret (x n) : Path p (.ret x) n (some x) n
  | bot (n) : Path p ⊥ n none n
  | node {a κ n b k z m} : p a n = some (b, k) → Path p (κ b) (n + k + 1) z m →
      Path p (.node a κ) n z m

/-- The selected path silently diverges after finitely many actions. -/
def Stops (p : Selector R) (c : Tree R X) (n : ℕ) : Prop :=
  ∃ m, Path p c n none m

/-- Keep the final clock on returned values. On reaching bottom only
finiteness matters, since simulation can shift a finite prefix. -/
structure Same (p : Selector R) (c d : Tree R X) (n : ℕ) : Prop where
  exits : ∀ x m, Path p c n (some x) m ↔ Path p d n (some x) m
  stops : Stops p c n ↔ Stops p d n

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop
