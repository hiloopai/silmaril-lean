module

public import Silmaril.SSA.UniformTotal.Example.Thms

/-! # Total upper trees on runs

Independent Silmaril results on **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4 (O1 and O2) at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `docs/ssa/ssa-v2/comparisons/uniform-total.md` and `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.TotalBounds.Example
open scoped ProdAlg

/-- O1 at a common ceiling and lockset, using the no-token post.
The two-token case follows by choosing the first ceiling to be zero. -/
theorem fixed_ceiling : ¬ Lab (result .none) loop (entry .none).ex :=
  not_loop (Obs.allows_none 1 ∅) (by intro e; cases e)

/-- O1 with two explicit obligation tokens and different ceilings. -/
theorem two_ceilings : ¬ Lab (result (.obs 0 ∅)) loop (entry (.obs 0 ∅)).ex :=
  not_loop (Obs.allows_self 0 ∅) (by simp [before])

end SSA.Pool.TotalBounds.Example
