module

public import Silmaril.SSA.CASMany.Step.Thms

/-! Keep the end roster in a counted run. Ordinary exits expose only
the main return. There are no new transitions here. -/

@[expose] public section
namespace SSA.CASMany

open RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A]

/-- Count steps of the supplied pool relation without dropping the final
configuration. Private names accumulate exactly as in counted exits. -/
inductive Steps {C M : Type} (step : C → M → Finset A → C → M → Prop) :
    ℕ → C → M → Finset A → C → M → Prop
  | nil (d m) : Steps step 0 d m ∅ d m
  | cons {k d m B e n D f o} : step d m B e n → Steps step k e n D f o →
      Steps step (k + 1) d m (B ∪ D) f o

variable [Infinite A]

abbrev RAPath (A : Type) [DecidableEq A] [Infinite A] :=
  Steps (RPoolStep (X := Val A) (Atomic.mach A))

abbrev SCPath (A : Type) [DecidableEq A] [Infinite A] :=
  Steps ((strong A).PoolStep (X := Val A))

/-- The returned numbers in the actual terminal roster, in bijection
with the old values 0 through N−1. Only main is a scheduler result. -/
structure Results (s : Finset (Thr A)) (σ : Pool A) (rank : Thr A → ℕ) : Prop where
  threads : σ.threads = s
  tree : ∀ i ∈ s, σ.tree i = some (Tree.ret (.num (rank i)))
  lt : ∀ i ∈ s, rank i < s.card
  once : ∀ j < s.card, ∃! i, i ∈ s ∧ rank i = j

end SSA.CASMany
