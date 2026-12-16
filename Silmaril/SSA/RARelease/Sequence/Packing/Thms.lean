module

public import Silmaril.SSA.RARelease.Sequence.Packing.Defs
import Silmaril.Proofs.SSA.RARelease.Sequence.Packing

/-! A uniform opening clock for all runs of an implementation. -/

@[expose] public section

namespace SSA.RARelease.Sequence

open RADKL Nom

variable {n : ℕ} {V X : Type} {p q : Prog n V X} {μ ρ : Mem n V} {a w : View n} {x : X}

theorem padded_ranks (b : ℕ) (μ : Mem n V) : Ranks (padded b μ) μ := Proofs.padded_ranks b μ

variable [Finite V]

theorem Run.bound (r : Run p μ a ρ w x) : ρ.card ≤ μ.card + p.budget := Proofs.bound r

variable [Nominal ℕ V] [Nominal ℕ X]

/-- Testing one padded store per opening snapshot and view suffices.
Only the implementation determines the required space. -/
theorem padded_iff {b : ℕ} (enough : p.budget ≤ b) :
    (raW ℕ V).Refines p.tree q.tree (compatible n V) ↔
      ∀ μ a, ValidMem μ → Down μ a → ∃ h, Represents (n := n) (padded b μ) μ a h ∧
        (raW ℕ V).RefAt p.tree q.tree h := Proofs.padded_iff enough

end SSA.RARelease.Sequence
