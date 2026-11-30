# Width-indexed SCCP facts for typed CFG bindings and edges

Diamond.SCCP uses `Semantics.Dataflow.Flat` for native producer facts and
gathers their operands with `Flat.map₂`. Loop.SCCP reuses that producer
analysis. The GCM value layer uses the same flat domain and lifting laws
over the pure CF evaluator's typed SSA names and operand lists.
[Diamond producer facts][diamond] · [Loop producer facts][loop] · [Shared flat domain][flat]

`GCM.SCCP.Values.Fact w` is `Flat (BitVec w.val)`. This instantiates `Flat`
with the same fixed-width word type used by the scalar Sea of Nodes emitter.
The information order puts unseen below every fact and each exact word below
overdefined. Distinct constants are incomparable. `height w` reuses
the shared rank with at most two strict ascents. `Flat.Covers` gives an empty,
singleton, or universal concretization, respectively. `Flat.join_covers`
preserves coverage from either input. [Word type][word] · [Domain laws][flat-thms] · [Value theorems][values]

`transfer` reads the operands in evaluator order. At a marked binding it
applies the real `Eval Op` when every operand is exact. A bottom operand
delays the transfer. With evidence for every operand, an overdefined operand
gives an overdefined result. An unmarked binding contributes bottom even
for a nullary operation. The transfer is monotone in the Boolean mark and the
pointwise input facts. Bottom records absence of value evidence and covers no
concrete word. [Transfer definitions][defs] · [Pure evaluator][eval]

`transfer_covers` shows that the result fact covers the exact word produced by
the primitive on covered concrete inputs at a marked binding. `letOp_sound`
uses the actual `Code.eval` equation: evaluation continues with that word
prepended to the concrete environment, for any terminator interpretation.
The reachability theorem for a checked closed inventory supplies the Boolean
premise for a visited block. The local value theorem takes input coverage as
a separate premise. [Value theorems][values] · [Execution marks][execution]

The regression uses the existing unsigned comparison evaluator from the loop
CF lowering. It compares two `i8` words and produces `i1`, checks that a
conflicting join gives overdefinition while an equal join retains its word,
and distinguishes a missing operand from an overdefined result. It checks
the nullary gate and a concrete CF return. [Regression][regression]

```sh
lake build --wfail +Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Values.Regression
```

## Successor packets and block arguments

`transferBlock` extends the source fact environment through each typed
binding with the shared `transfer`, then queries an occurrence of the
terminator. An unmarked source has no admitted occurrences. An unseen
conditional guard defers both arms, an exact guard admits its concrete bit's
arm, and an overdefined guard admits both arms. An admitted packet tracks
each block argument independently in operand order.
[Successor definitions][successor-defs] · [Pure CF evaluator][cf]

`evalWithSlot` runs `Code.eval` and the existing terminator evaluator with
slot tags on edge labels. `evalWithSlot_projects` erases the tags and
recovers the ordinary evaluation result. This keeps parallel occurrences
distinct even when both target the same label. For a marked source with
covered inputs, `transferBlock_of_eval_branch` admits the exact slot selected
by the evaluator and covers the typed frame it produces. [Successor theorems][successors]

`joinIncoming` joins argument facts coordinate by coordinate for the exact
typed destination. Absent packets and packets for other labels contribute
bottom. `joinIncoming_covers` passes coverage from each contributing packet
to the join. `joinIncoming_of_eval_branch` applies this directly to an
ordinary block evaluation when its source occurrences are included in the
join. The transfer is monotone in source marks and facts, and the join is
monotone as packets grow at the same target or new packets are admitted.
[Successor theorems][successors]

In the CFG regression, the two entry slots carry `(3, 1)` and `(9, 1)` to the
same `[i8, i1]` destination. Concrete evaluation selects each packet on a
different input. The admitted join gives overdefined for `i8` and retains
`1` for `i1`. The regression also checks an unseen guard, an unmarked source,
and a different label with the same argument types. Using the source's local
literal as the guard rules out the false slot on every concrete input.
[Successor regression][successor-regression]

```sh
lake build --wfail +Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Values.Successors.Regression
```

## Execution soundness from a post-fixpoint

`GCM.SCCP.Global.Closed` requires an entry mark and checks the exact slot
queries for the entry and the supplied finite block inventory. Every
admitted packet must have a recorded source occurrence and a represented,
marked typed target. Each represented destination's argument facts must
dominate the pointwise join of the admitted packets. These obligations are
stated over the abstract transfer and inventory. Concrete interpretation
additionally requires the entry facts to cover the chosen input.
[Global definitions][global-defs]

The executable `step` sweeps the inventory and its three possible slots,
using the shared typed transfer and join. It is monotone in the pointwise
state comparison. `closed_of_step_le` derives the `Closed` obligations from
`step cfg evalOp blocks seed state ≤ state` and the existing
`Dominance.checkClosed` check. For the membership obligation, every admitted
packet names the actual structural target of its slot. `entry_covers_of_step_le`
transfers coverage from the supplied seed to the candidate entry facts.
[Global theorems][global-thms] · [Inventory check][check-closed]

`arrives_sound` inducts over concrete `Execution.evalAt` transitions from
entry. At a successor, the proof appends the covered original input to the
covered block arguments, uses the selected slot and its packet from the
local transfer, then lifts packet coverage through the destination join.
`traversed_sound` proves that each selected slot is admitted and recorded.
`evalAt_branch_sound` provides the exact-slot witness for an ordinary branch
result, and `runPrefix_sound` connects the arrival invariant to the existing
fuelled prefix. Finite prefixes of nonreturning executions are included.
[Global theorems][global-thms] · [Concrete execution][concrete-execution]

The regression checks a post-fixpoint for a CFG that enters a loop with `1`.
The first backedge selects the true slot and the next selects the false slot.
Both produce the same frame carrying `0`, and both exact slots are recorded.
The invariant covers the repeated arrival. A finite indexed state order and
termination and leastness of a solver for the combined equations remain
follow-up work, along with rewrite preservation. [Global regression][global-regression]

```sh
lake build --wfail +Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Global.Regression
```

[flat]: ../../Silmaril/Semantics/Dataflow/Flat/Defs.lean
[flat-thms]: ../../Silmaril/Semantics/Dataflow/Flat/Thms.lean
[diamond]: ../../Silmaril/SSA/SeaOfNodes/Diamond/SCCP/Defs.lean
[loop]: ../../Silmaril/SSA/SeaOfNodes/Loop/SCCP/Defs.lean
[word]: ../../Silmaril/SSA/SeaOfNodes/MLIR/Defs.lean
[eval]: ../../Silmaril/SSA/MLIR/Pure/Defs.lean
[defs]: ../../Silmaril/SSA/SeaOfNodes/GCM/SCCP/Values/Defs.lean
[values]: ../../Silmaril/SSA/SeaOfNodes/GCM/SCCP/Values/Thms.lean
[execution]: ../../Silmaril/SSA/SeaOfNodes/GCM/SCCP/Reachability/Execution/Thms.lean
[regression]: ../../Silmaril/Proofs/SSA/SeaOfNodes/GCM/SCCP/Values/Regression.lean
[cf]: ../../Silmaril/SSA/MLIR/CF/Basic/Defs.lean
[successor-defs]: ../../Silmaril/SSA/SeaOfNodes/GCM/SCCP/Values/Successors/Defs.lean
[successors]: ../../Silmaril/SSA/SeaOfNodes/GCM/SCCP/Values/Successors/Thms.lean
[successor-regression]: ../../Silmaril/Proofs/SSA/SeaOfNodes/GCM/SCCP/Values/Successors/Regression.lean
[global-defs]: ../../Silmaril/SSA/SeaOfNodes/GCM/SCCP/Global/Defs.lean
[global-thms]: ../../Silmaril/SSA/SeaOfNodes/GCM/SCCP/Global/Thms.lean
[global-regression]: ../../Silmaril/Proofs/SSA/SeaOfNodes/GCM/SCCP/Global/Regression.lean
[check-closed]: ../../Silmaril/SSA/SeaOfNodes/GCM/Dominance/Defs.lean
[concrete-execution]: ../../Silmaril/SSA/SeaOfNodes/GCM/Execution/Defs.lean
