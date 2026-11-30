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

The equations use only the entry and the listed blocks. `solve` accepts the
supplied inventory as given. For a whole-CFG interpretation, supply a
successor-closed inventory, which can be validated separately with
`GCM.Dominance.checkClosed`. Equivalence to semantic path reachability remains
open. [Closure check][dominance]

`solve_fixed` and `solve_isLeast` (`Thms.lean`) instantiate the generic
theorems directly: no new fixed-point argument is proved here.
`solve_iterateUntilStable` gives the same fact as a checkable
sweep-until-stable loop. [Theorems][thms]

## Example

The fixture is a diamond (`entry` branches to `left`/`right`, both join at
`header`) with a loop (`header` takes the backedge to `latch` and back, or
exits) and one listed block, `dead`, with no incoming edge anywhere in the
CFG. `solve` marks the entry and all of `left`/`right`/`header`/`latch`/`exit`,
and leaves `dead` unmarked. [Example][example] · [Regression][regression]

```sh
lake build --wfail +Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Reachability.Regression
lake env leanchecker Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Defs
lake env leanchecker Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Thms
lake env leanchecker Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Example.Defs
lake env leanchecker Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Reachability.Regression
```

[thesis]: https://hdl.handle.net/1911/16807
[coverage]: sea-of-nodes/coverage.md#rice-dissertation
[heightbound]: ../../Silmaril/Semantics/Dataflow/FiniteHeight/Thms.lean
[dominance]: ../../Silmaril/SSA/SeaOfNodes/GCM/Dominance/Defs.lean
[defs]: ../../Silmaril/SSA/SeaOfNodes/GCM/SCCP/Reachability/Defs.lean
[thms]: ../../Silmaril/SSA/SeaOfNodes/GCM/SCCP/Reachability/Thms.lean
[example]: ../../Silmaril/SSA/SeaOfNodes/GCM/SCCP/Reachability/Example/Defs.lean
[regression]: ../../Silmaril/Proofs/SSA/SeaOfNodes/GCM/SCCP/Reachability/Regression.lean
