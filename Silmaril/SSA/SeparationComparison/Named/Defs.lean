module

public import Silmaril.SSA.SeparationComparison.Frames.Thms

/-! Sequence tests with fresh names for Neel Krishnaswami's *ssa-v2* (A3).
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.SeparationComparison
open Nom

variable {A W : Type} [DecidableEq A] {E : Env A W} [MulAction (FinPerm A) E.Q]

/-- Close each edge of a single labelled branch under permutations fixing D.
The position is inert. Consecutive edges must agree on the actual shared
state, but need not use the same permutation. -/
def Branch.orbit (p : Branch E) (D : Finset A) : Env A W where
  Q := ℕ × E.Q
  frame t := E.frame t.2
  move t N b u := u.1 = t.1 + 1 ∧ ∃ (π : FinPerm A) (L : Finset A),
    (∀ a ∈ D, π a = a) ∧ p.event t.1 = some (L, b) ∧
    t.2 = π • p.state t.1 ∧ N = L.map π.toEmbedding ∧ u.2 = π • p.state u.1

instance Branch.orbitAction (p : Branch E) (D : Finset A) : MulAction (FinPerm A) (p.orbit D).Q where
  smul π t := (t.1, π • t.2)
  one_smul t := congrArg (Prod.mk t.1) (one_smul _ t.2)
  mul_smul π σ t := congrArg (Prod.mk t.1) (mul_smul π σ t.2)

end SSA.SeparationComparison
