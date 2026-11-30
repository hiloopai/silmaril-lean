module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Defs
import Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Reachability.Paths

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability

open Silmaril.MLIR.Arith (Width)
open Silmaril.MLIR.CF (Cfg)
open Silmaril.MLIR.Pure (OpSignature)
open Silmaril.Semantics.Dataflow.FiniteHeight (HeightBound)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}
variable [DecidableEq (Target Label)]
variable {cfg : Cfg Op Label Input Result} {blocks : List (Target Label)}

/-- `solve` stabilizes: sweeping the equations once more from the computed
assignment changes nothing. `solve` applies exactly `blocks.length + 1`
rounds, counting the anonymous entry, from the bottom assignment (nothing
marked), the thesis's optimistic extremal initialization. This is a direct
instance of the existing generic finite-height solver
(`HeightBound.solve_fixed`); no new fixed-point argument is proved here. -/
theorem solve_fixed : transfer cfg blocks (solve cfg blocks) = solve cfg blocks :=
  (heightBound blocks).solve_fixed (transferHom cfg blocks)

/-- `solve` is the *least* fact assignment solving the equations: every
other solution of the equations lies above it, pointwise. This is the
ascending, least-fixed-point reading dual to the thesis's descending,
greatest-fixed-point statement (§§3.2–3.5); `HeightBound.solve_dual_isGreatest`
gives that dual direction generically for any `OrderTop` carrier. -/
theorem solve_isLeast :
    IsLeast {x | transfer cfg blocks x = x} (solve cfg blocks) :=
  (heightBound blocks).solve_isLeast (transferHom cfg blocks)

instance : DecidableEq (Ix blocks) := inferInstanceAs (DecidableEq (Option (Fin blocks.length)))

instance : Fintype (Ix blocks) := inferInstanceAs (Fintype (Option (Fin blocks.length)))

instance : DecidableEq (State blocks) := Fintype.decidablePiFintype

/-- The same stabilized assignment is what a checked sweep-until-no-change
loop reports, one round past the certified bound -- the "sweep solver"
reading of the same fact, with an explicit, checkable stopping test
instead of a fixed fuel count. Also a direct instance of existing generic
machinery (`HeightBound.iterateUntilStable_eq_some`). -/
theorem solve_iterateUntilStable :
    Silmaril.Semantics.Dataflow.iterateUntilStable (transferHom cfg blocks)
        ((heightBound blocks).bound + 1) ⊥ = some (solve cfg blocks) :=
  (heightBound blocks).iterateUntilStable_eq_some (transferHom cfg blocks)

/-- A mark is equivalent to a finite structural entry path through the supplied indices. -/
theorem solve_eq_true_iff_indexedEntryPath (i : Ix blocks) :
    solve cfg blocks i = true ↔ IndexedEntryPath cfg blocks i :=
  ⟨Proofs.indexedEntryPath_of_least solve_isLeast, Proofs.mark_of_indexedEntryPath solve_fixed⟩

/-- With successor closure checked, the mark at `i` characterizes whole-CFG
structural reachability of the block that `i` names. -/
theorem solve_eq_true_iff_reachable (checked : Dominance.checkClosed cfg blocks = true)
    {i : Ix blocks} {b : BlockId Label} (target : i.toBlockId = b) :
    solve cfg blocks i = true ↔ Reachable cfg b :=
  (solve_eq_true_iff_indexedEntryPath i).trans (Proofs.indexedEntryPath_iff_reachable checked target)

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability
