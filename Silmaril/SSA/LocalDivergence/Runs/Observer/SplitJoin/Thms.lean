module

public import Silmaril.SSA.LocalDivergence.Runs.Observer.SplitJoin.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Observer.Schedule
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Observer.Cycle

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

/-- Validity on runs, with no ordinary exit. The target drops the
remembered ID in both phases. No premise about the client is assumed. -/
theorem square : Square (poolEqRuns ℕ) ∅ (invariant ℕ) (invariant Unit) ∅ source target erase :=
  Proofs.square

/-- At every input and its prescribed part, the two loops agree
for every fitting named test. -/
theorem feedback (x : State ℕ) (D : Finset ℕ) (hx : supp x ⊆ D) (hp : supp (owned x) ⊆ D) :
    (poolEqRuns ℕ).Rel (Machine.namesPost ∅) (fun _ => ∅) D
      (Tree.dagger source x) (Tree.dagger target (erase x)) (owned x) :=
  equation_of_joinedBatches _root_.SSA.Std.equivariantD16 _root_.SSA.Std.noInventD16 Heap.w1
    _root_.SSA.Std.localActD16 finiteOutcomes square (Finset.empty_subset _) hx batches ⟨rfl, hp⟩

end
end SSA.Designated.SC.Std.SplitJoin
