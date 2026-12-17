module

public import Silmaril.SSA.Krishnaswami.Thread.Held.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4 at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Pool.TotalBounds

universe u
variable {A W F : Type u}

/-- Levels represented by actual held cells in the owned part. -/
def heldLevels (lvl : F → ℕ) (p : Part A W F) : Set ℕ :=
  {n | ∃ a c, p.2.2.1.val a = some c ∧ c.held = true ∧ lvl c.fml = n}

/-- Recorded levels that this part does not account for. -/
def extra (lvl : F → ℕ) (p : Part A W F) (O : Finset ℕ) : Set ℕ :=
  (↑O : Set ℕ) \ heldLevels lvl p

end SSA.Pool.TotalBounds
