module

public import Silmaril.SSA.Refinement.StopTransfer.Examples.Defs
public import Silmaril.SSA.Refinement.RunValidity.Runs
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms
import Silmaril.Proofs.SSA.Refinement.StopTransfer.Examples

/-! # Knowledge at stop need not be observable

New Silmaril counterexample to unrestricted (R-s) transfer after (O2).
See **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§§4, 6, revision `5f29657e4c03b9bd407e591ba9a912bad3c82c35`,
and NOTICES/KrishnaswamiSSA. The safety-based (H3) is unchanged.
-/

public section

namespace SSA.Refinement.StopTransfer.Examples

open Pool SepAlg Nom Machine.DetCounter Observations.Examples NoFault.Examples
open scoped ProdAlg
attribute [local instance] Observations.Examples.parts Observations.Examples.tokens

local notation "M" => mach ℕ
local notation "D₀" => ({0,1} : Finset ℕ)

/-- Knowing more names preserves the stop post. -/
theorem counted_mono : Monotone counted :=
  Proofs.counted_mono

/-- The immediate and delayed stops agree under the five observations on the no-fault domain. -/
theorem equiv : NoFault.EquivS M sem counted D₀ deposit delayed emp :=
  Proofs.equiv

/-- A fitting singleton can stop detached at exactly the initial index. -/
theorem witness :
    let o := some PUnit.unit
    let σ : Config := Cfg.one Tbl.nil 0 deposit emp o
    Start idle D₀ Tbl.nil 0 emp o .unit ∧ StopOk sem counted o ∧ Fits sem σ (idle.part .unit) ∧
    ∃ τ, RunValidity.StopStep M sem idle 0 emp (D₀, σ, .unit) (D₀, τ, .unit) :=
  Proofs.witness

/-- The upper tree satisfies the stronger outbox triple. The lower tree violates both
its live-stop obligation and the actual stop history, even at the empty suffix. -/
theorem counted_gap :
    NoFault.EquivS M sem counted D₀ deposit delayed emp ∧
    Outbox.Valid M sem (fun _ => Set.univ) counted D₀ delayed emp ∧
    ¬ NoFault.Stops M sem counted D₀ deposit emp ∧
    ¬ RunValidity.ValidRuns M sem (fun _ => Set.univ) counted D₀ deposit emp :=
  Proofs.counted_gap

/-- Even with a constant return post and a monotone stop post, the source run triple
need not transfer along five-clause equality on the no-fault domain. -/
theorem source_gap :
    NoFault.EquivS M sem counted D₀ deposit delayed emp ∧
    Pool.ValidRuns M sem (fun _ => Set.univ) counted D₀ delayed emp ∧
    ¬ Pool.ValidRuns M sem (fun _ => Set.univ) counted D₀ deposit emp :=
  Proofs.source_gap

end SSA.Refinement.StopTransfer.Examples
