module

public import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Detached.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Detached
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Phase
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Turns

/-!
# Feedback and infinitely many marks with an unjoined child

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.Detached

open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunLimit
open Nom Pool SepAlg
open SplitJoin (Owned emptyPost)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

/-- Validity and full equality on runs of the projected bodies at every entry. -/
theorem square : Square (poolEqRuns ℕ) ∅ (invariant ℕ) (invariant Unit) ∅ source target erase :=
  Proofs.square

/-- After detachment the remembered ID need not be in the part. -/
theorem forgets : ¬ KeepsNames ∅ (invariant ℕ) erase := Proofs.forgets

/-- From the initial phase no positive batch satisfies the join check. -/
theorem not_joined : ¬ UniformSwap.JoinedBatches (invariant ℕ) source := Proofs.not_joined

/-- Every internal path in the projected open tests is eventually
constant in its configuration. This certificate works for any source. -/
theorem recurrent (x : State Unit) (p : Owned) (D : Finset ℕ) :
    Pool.RunLimit.RecurrentAt (model ℕ).Mt (thr ℕ).sem D (Tree.dagger target x) p :=
  Proofs.recurrent x p D

/-- Full equation with the original empty exit post. -/
theorem feedback (x : State ℕ) (D : Finset ℕ) (hx : supp x ⊆ D) :
    (poolEqRuns ℕ).Rel (Machine.namesPost ∅) (fun _ => ∅) D
      (Tree.dagger source x) (Tree.dagger target (erase x)) emp :=
  unif_of_recurrent square (Finset.empty_subset _) hx
    ⟨rfl, supp_subset fun π _ => NomSepAlg.smul_emp π⟩ (recurrent _ _ _)

/-- This observer has no fixed parameters. -/
theorem meter_named : meter.Named ∅ := Proofs.meter_named

variable {σ : Config}

/-- The actor-specific turn is also a step of the observer system. -/
theorem Turn.step {t D V} (h : Turn σ t D V) (q : ℕ) : system.step (D, σ, q) (V, σ, q) :=
  Proofs.turn_step h q

/-- The following block can be repeated at *every* reservation.
Both actors take turns and the observer then marks a fresh name. -/
theorem block (fit : Fits (thr ℕ).sem σ emp) (a : σ.pool.val 0 = some (spin Unit, emp))
    (b : σ.pool.val 1 = some (spin Unit, emp)) (D : Finset ℕ) (q : ℕ) :
    ∃ V U K j, Turn σ 0 D V ∧ Turn σ 1 V U ∧ system.move (U, σ, q) true (K, σ, j) ∧
      j ∉ U ∧ j ∈ K :=
  Proofs.block fit a b D q

/-- Realize fork and detach, then repeat the block. The child's
token persists even though its table entry is gone. -/
theorem witness : ∃ K σ, system.SReach ({0}, initial, 0) (K, σ, 0) ∧
    Fits (thr ℕ).sem σ emp ∧ σ.pool.val 0 = some (spin Unit, emp) ∧
    σ.pool.val 1 = some (spin Unit, emp) ∧ σ.tok.val 1 = some emptyPost ∧ σ.th.val 1 = none ∧
    system.Inf (K, σ, 0) :=
  Proofs.witness

end
end SSA.Designated.SC.Std.Detached
