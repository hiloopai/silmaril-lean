module

public import Silmaril.SSA.LocalDivergence.Runs.Observer.SplitJoin.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Observer.Schedule

/-!
# An SC loop that joins in the next round

Independent results on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, (O) at
`64f20713c8112010468463a5306e49e4acf802cb`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.SplitJoin

open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunLimit
open Nom SepAlg Pool Pool.UniformSwap
open scoped Pointwise ProdAlg

noncomputable section

/-- In the idle phase, even cuts suffice. In the waiting phase, odd cuts suffice. -/
theorem batches : JoinedBatches (invariant ℕ) source := Proofs.batches

/-- The fork in the first round outlives that round. -/
theorem not_joined (a : ℕ) : ¬ Joined ∅ (source (.inl a)) := Proofs.not_joined a

/-- Even with a live handle, the previous ID need not be retained by the projection. -/
theorem forgets : ¬ KeepsNames ∅ (invariant ℕ) erase := Proofs.forgets

end
end SSA.Designated.SC.Std.SplitJoin
