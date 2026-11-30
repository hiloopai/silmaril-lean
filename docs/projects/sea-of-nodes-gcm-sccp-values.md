# Width-indexed SCCP facts for typed CFG bindings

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
a separate premise. A CFG-wide value invariant, a combined fixed point, and
rewriting correctness remain open. [Value theorems][values] · [Execution marks][execution]

The regression uses the existing unsigned comparison evaluator from the loop
CF lowering. It compares two `i8` words and produces `i1`, checks that a
conflicting join gives overdefinition while an equal join retains its word,
and distinguishes a missing operand from an overdefined result. It checks
the nullary gate and a concrete CF return. [Regression][regression]

```sh
lake build --wfail +Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Values.Regression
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
