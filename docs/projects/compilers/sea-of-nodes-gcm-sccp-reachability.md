# Reachability as a monotone finite-height dataflow solve

Clifford Noel Click, Jr., *Combining Analyses, Combining Optimizations*
(Rice TR, Feb. 1995, [handle 1911/16807][thesis]) states the optimistic
assumption in Ch. 2: initially assume nothing executes, and mark a block
reachable only once an edge from an already-marked block proves it. §§3.2–3.5
instantiate a monotone finite-height framework and establish termination at
a fixed point in the thesis's order. This is the first instance of that
framework over a supplied finite CFG inventory, independent of control
shape. The existing `Diamond.SCCP`/`Loop.SCCP` trees already combine
reachability with constant facts, but only for their own fixed diamond or
single-latch shapes.
[Rice record][thesis] · [Coverage ledger][coverage]

## What this is, and is not

Reachability is a *may* fact, so this gives the **ascending**, **least**
fixed-point reading, from the bottom (`⊥`, nothing marked) — directly
the thesis's own optimistic initialization, not its dual. The existing
generic `HeightBound.solve_dual_isGreatest` gives the descending, greatest
fixed-point reading for any `OrderTop` carrier, for a future instance that
needs it.

This is a reachability-only fact domain. It does not propagate constant
values, does not combine with GVN (thesis §§3.6–3.9), and is not a general
pass: it is one concrete instance of the generic solver, with its own
stabilization theorem, standing beside the existing shape-specific SCCP
work rather than replacing or generalizing it.

## Reusing the existing generic solver

`Silmaril.Semantics.Dataflow.FiniteHeight.HeightBound` already proves, for
any `PartialOrder`/`OrderBot` carrier and monotone operator `f`, that
`height.solve f := f^[height.bound] ⊥` is a fixed point
(`solve_fixed`) and the least one (`solve_isLeast`), and that a
checkable sweep-until-no-change loop reports the same value
(`iterateUntilStable_eq_some`). This file supplies only the concrete fact
domain and transfer function this instance needs, reusing that solver and
the existing executable adjacency (`GCM.Dominance.hasEdge`) as-is.
[Generic solver][heightbound] · [Dominance adjacency][dominance]

`GCM.SCCP.Reachability.Ix blocks` indexes the anonymous entry and each
block of a supplied finite inventory, independent of any ambient `Fintype`
instance for the CFG's label type. `transfer` is one round of Kildall's
equations (*Optimising Compilers* notes §2, p. 8), specialized to the
Boolean lattice: the entry is always marked, and a listed block is marked
once some already-marked predecessor -- entry included -- has an edge into
it. `transfer_mono` proves it monotone. `heightBound` gives each index a
two-point rank (unmarked/marked), so the combined bound is the inventory
size plus one. `solve` sweeps from the all-unmarked bottom for exactly that
many rounds.
[Definitions][defs]

`solve_fixed` and `solve_isLeast` (`Thms.lean`) instantiate the generic
theorems directly: no new fixed-point argument is proved here.
`solve_iterateUntilStable` gives the same fact as a checkable
sweep-until-stable loop. [Theorems][thms]

## Structural path correspondence

`IndexedEntryPath cfg blocks i` is an inductive proposition built from entry
and finite extensions along `hasEdge` between indices in the supplied
inventory. `solve_eq_true_iff_indexedEntryPath` says exactly those endpoints
are marked. Induction on paths uses `solve_fixed` to show that every path
endpoint is marked. For the converse, the characteristic assignment of path
existence is itself a fixed point, so `solve_isLeast` places the computed marks
below it. This equivalence applies to any supplied inventory, including
incomplete inventories and duplicate targets. [Definitions][defs] · [Theorems][thms]

`solve_eq_true_iff_reachable` gives the whole-CFG result for a target `b`
under `Dominance.checkClosed cfg blocks = true` and `i.toBlockId = b`.
The adjacency bridge recovers a source slot for each indexed edge, and
successor closure lets each predecessor on a CFG entry path be represented
by an index. Both arms of a conditional contribute structural edges.
[CFG paths][gcm-paths] · [Dominance theorems][dominance-thms] · [Theorems][thms]

## Concrete execution prefixes

`GCM.Execution.runPrefix` records each block evaluated from entry, in execution
order. It uses `Code.eval` and `Terminator.eval` with the same input and evaluated
block arguments as `Cfg.runBlock`. Each evaluated block consumes one unit of
fuel. A return stops the prefix, and exhaustion leaves the pending block out of
the visit list. `runPrefix_result` recovers the original `Cfg.run` result at the
same budget. [Pure CFG runner][cf] · [Prefix definitions][execution-defs] · [Prefix theorems][execution-thms]

`evalAt_branch_target` follows the branch selected by the concrete evaluator,
including the guard after local bindings, and recovers its typed structural
edge. This gives `reachable_of_mem_runPrefix` independently of the inventory.
Under `Dominance.checkClosed cfg blocks = true`,
`exists_marked_index_of_mem_runPrefix` gives a matching marked index for every
visit. `solve_eq_true_of_mem_runPrefix` applies to every index naming that block.
Marks may include blocks skipped on a particular input. A general converse
from marking to concrete feasibility, constant propagation, and preservation
after removing code remain open in this development.
[Prefix theorems][execution-thms] · [Mark soundness][execution-soundness]

## Example

The fixture is a diamond (`entry` branches to `left`/`right`, both join at
`header`) with a loop (`header` takes the backedge to `latch` and back, or
exits) and one listed block, `dead`, with no incoming edge anywhere in the
CFG. `solve` marks the entry and all of `left`/`right`/`header`/`latch`/`exit`,
and leaves `dead` unmarked. The regression constructs a path that returns from
`latch` to `header` before reaching `exit`, rules out an indexed path to `dead`,
and checks that omitting the intermediate blocks removes the indexed path to
`exit`. Both arms are structurally marked. The zero input takes only `right`
and returns from `exit`. The one input takes `left` and revisits `header` and
`latch` before exhausting its budget. The regression excludes `dead` for every
input and budget. [Example][example] · [Regression][regression]

```sh
lake build --wfail +Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Reachability.Regression
lake env leanchecker Silmaril.SSA.SeaOfNodes.GCM.Dominance.Thms
lake env leanchecker Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Defs
lake env leanchecker Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Reachability.Paths
lake env leanchecker Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Thms
lake env leanchecker Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Example.Defs
lake env leanchecker Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Reachability.Regression
```

[thesis]: https://hdl.handle.net/1911/16807
[coverage]: sea-of-nodes/coverage.md#rice-dissertation
[heightbound]: ../../../Silmaril/Semantics/Dataflow/FiniteHeight/Thms.lean
[gcm-paths]: ../../../Silmaril/SSA/SeaOfNodes/GCM/Defs.lean
[cf]: ../../../Silmaril/SSA/MLIR/CF/Basic/Defs.lean
[dominance]: ../../../Silmaril/SSA/SeaOfNodes/GCM/Dominance/Defs.lean
[dominance-thms]: ../../../Silmaril/SSA/SeaOfNodes/GCM/Dominance/Thms.lean
[defs]: ../../../Silmaril/SSA/SeaOfNodes/GCM/SCCP/Reachability/Defs.lean
[thms]: ../../../Silmaril/SSA/SeaOfNodes/GCM/SCCP/Reachability/Thms.lean
[execution-defs]: ../../../Silmaril/SSA/SeaOfNodes/GCM/Execution/Defs.lean
[execution-thms]: ../../../Silmaril/SSA/SeaOfNodes/GCM/Execution/Thms.lean
[execution-soundness]: ../../../Silmaril/SSA/SeaOfNodes/GCM/SCCP/Reachability/Execution/Thms.lean
[example]: ../../../Silmaril/SSA/SeaOfNodes/GCM/SCCP/Reachability/Example/Defs.lean
[regression]: ../../../Silmaril/Proofs/SSA/SeaOfNodes/GCM/SCCP/Reachability/Regression.lean
