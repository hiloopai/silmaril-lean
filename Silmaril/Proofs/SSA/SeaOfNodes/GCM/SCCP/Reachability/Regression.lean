module

import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Example.Defs
meta import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Example.Defs
import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Execution.Thms

namespace Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Reachability.Regression

open Silmaril.MLIR.Arith (Env)
open Silmaril.MLIR.Pure (Eval i1)
open Silmaril.SSA.SeaOfNodes.GCM
open Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability
open Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Example

-- Positions in `blocks`: 0 left, 1 right, 2 header, 3 latch, 4 exit, 5 dead.
-- `left`/`right`/`header` form the diamond; `header`/`latch` are the
-- backedge; `dead` has no incoming edge in the whole CFG.

example : solve cfg blocks none = true := by decide
example : solve cfg blocks (some ⟨0, by decide⟩) = true := by decide
example : solve cfg blocks (some ⟨1, by decide⟩) = true := by decide
example : solve cfg blocks (some ⟨2, by decide⟩) = true := by decide
example : solve cfg blocks (some ⟨3, by decide⟩) = true := by decide
example : solve cfg blocks (some ⟨4, by decide⟩) = true := by decide
example : solve cfg blocks (some ⟨5, by decide⟩) = false := by decide

-- The positions line up with the intended labels.
example : blocks.get (⟨5, by decide⟩ : Fin blocks.length) = target .dead := by decide

-- A finite structural path can traverse the backedge before taking the exit.
private theorem indexedExitViaBackedge : IndexedEntryPath cfg blocks (some ⟨4, by decide⟩) := by
  have left : IndexedEntryPath cfg blocks (some ⟨0, by decide⟩) := .step .entry (by decide)
  have header : IndexedEntryPath cfg blocks (some ⟨2, by decide⟩) := left.step (by decide)
  have latch : IndexedEntryPath cfg blocks (some ⟨3, by decide⟩) := header.step (by decide)
  have headerAgain : IndexedEntryPath cfg blocks (some ⟨2, by decide⟩) := latch.step (by decide)
  exact headerAgain.step (by decide)

example : solve cfg blocks (some ⟨4, by decide⟩) = true :=
  (solve_eq_true_iff_indexedEntryPath _).mpr indexedExitViaBackedge

example : ¬ IndexedEntryPath cfg blocks (some ⟨5, by decide⟩) := by
  intro path
  exact (by decide : solve cfg blocks (some ⟨5, by decide⟩) ≠ true)
    ((solve_eq_true_iff_indexedEntryPath _).mpr path)

example : Reachable cfg (block .exit) :=
  (solve_eq_true_iff_reachable (cfg := cfg) (blocks := blocks) (by decide)
    (i := some ⟨4, by decide⟩) rfl).mp (by decide)

-- Omitting the intermediate blocks removes the indexed path to `exit`.
example : ¬ IndexedEntryPath cfg [target .exit] (some ⟨0, by decide⟩) := by
  intro path
  exact (by decide : solve cfg [target .exit] (some ⟨0, by decide⟩) ≠ true)
    ((solve_eq_true_iff_indexedEntryPath _).mpr path)

private def evalOp : Eval (fun _ _ => Unit) := fun _ _ => 0

private def input (value : BitVec 1) : Env [i1] := .cons value .nil

private theorem closed : Dominance.checkClosed cfg blocks = true := by decide

private theorem falseVisits : (Execution.runPrefix cfg evalOp 6 (input 0)).visited =
    [none, block .right, block .header, block .exit] := rfl

-- Both arms have structural marks. A zero input takes only the right arm.
example : solve cfg blocks (some ⟨0, by decide⟩) = true ∧
    solve cfg blocks (some ⟨1, by decide⟩) = true ∧
    block .right ∈ (Execution.runPrefix cfg evalOp 6 (input 0)).visited ∧
    block .left ∉ (Execution.runPrefix cfg evalOp 6 (input 0)).visited := by
  rw [falseVisits]
  decide

example : solve cfg blocks (some ⟨1, by decide⟩) = true :=
  solve_eq_true_of_mem_runPrefix closed (i := some ⟨1, by decide⟩) (by rw [falseVisits]; decide)

example : (Execution.runPrefix cfg evalOp 6 (input 0)).result = some (input 0) :=
  (Execution.runPrefix_result cfg evalOp 6 (input 0)).trans rfl

-- A one input enters the loop. The budget records repeated visits with no return.
example : (Execution.runPrefix cfg evalOp 6 (input 1)).visited =
    [none, block .left, block .header, block .latch, block .header, block .latch] := rfl

example : (Execution.runPrefix cfg evalOp 6 (input 1)).result = none :=
  (Execution.runPrefix_result cfg evalOp 6 (input 1)).trans rfl

example (fuel : Nat) (values : Env [i1]) :
    block .dead ∉ (Execution.runPrefix cfg evalOp fuel values).visited := by
  intro visited
  exact (by decide : solve cfg blocks (some ⟨5, by decide⟩) ≠ true)
    (solve_eq_true_of_mem_runPrefix closed (i := some ⟨5, by decide⟩) visited)

-- Stabilization and leastness apply directly to this concrete instance;
-- both are generic facts, reused here, not reproved.
example : transfer cfg blocks (solve cfg blocks) = solve cfg blocks := solve_fixed
example : IsLeast {x | transfer cfg blocks x = x} (solve cfg blocks) := solve_isLeast

-- The checkable sweep-until-stable loop agrees with the fixed-budget solve.
example :
    Silmaril.Semantics.Dataflow.iterateUntilStable (transferHom cfg blocks)
        ((heightBound blocks).bound + 1) ⊥ = some (solve cfg blocks) :=
  solve_iterateUntilStable

end Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Reachability.Regression
