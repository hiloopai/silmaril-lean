# CFGBase graph normalization

`Graph.normalize g fuel tag arm` models the graph edits in
[angr 9.2.179 CFGBase](https://github.com/angr/angr/blob/9c7d92bfc48adc0a40e05b9de2129428939472e8/angr/analyses/cfg/cfg_base.py#L1137-L1406).
Import `Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Thms`.
Fuel counts groups. Exhaustion is a model limit. Empty instruction-list pops
and unsupported constructors return `indexError` and `valueError`.
Errors discard partial state. Python mutates in place.

## Observations and assumptions

Supply an ordered simple directed graph with unique dictionary keys, existing
endpoints and edges in insertion order. Use distinct origins, initially zero
generations, natural addresses and sizes, and interned contexts (zero for
CFGFast). Node equality models distinct objects with stable fields. It
excludes angr-specific equality collisions. ARM mode clears bit zero for the
size subtraction only. Instruction addresses are supplied explicitly.
Constructor defaults, architecture detection and recovery are outside the model.

Ordinary nodes enter groups by exclusive end and context, in order of second
occurrence. Stable descending start selects the suffix. Prefix lookup checks
pending groups before singletons. Construction copies function, block and Thumb
fields and scans instruction addresses up to the cut, popping the last retained
address on overshoot. Prefix collisions can schedule further groups.

Successors with earlier instruction addresses disappear. Missing and null
addresses pass. Existing suffix destinations win before self-loop redirection.
Incoming edges from the entire list of other nodes are excluded. Adding an
existing edge updates supplied attributes, including on the final boring link.
Extra attributes are opaque strings with distinct non-reserved keys.
Jump tables and indirect jumps use address keys globally. The suffix wins,
otherwise the first available payload wins. Cleanup can even delete the
winner on tied starts. Payloads have no aliases and their address is implicit
in the key. Model index mutations are observed as ordered replacement events
under the old block ID. Internal indexes, logging, other object fields and
arbitrary Python exceptions are outside the observation.

## Unequal ends

The adjacent-pair scan only runs after draining a nonempty group queue.
An input with only unequal ends can return unchanged with the normalized flag
set. The scan snapshots sorted lists by context, enqueues a pair under the
earlier node's end only if both keys remain, then removes both keys even if
one was already absent. The suffix is later stored under the queued key,
which can differ from its actual end. In the chain fixture the scan queues
[30,40) with [35,44), then removes the key for [41,49) without scheduling
that neighbor. Overlap survives. A nested suffix can lose the enclosing tail.
No global disjointness, coverage, termination or idempotence claim follows.

## Local guarantees and VEX projection

`removed` excludes all incident edges of the removed object after rewiring
when it belongs to the other nodes and differs from prefix and suffix.
`link` fixes the final jump kind and instruction address even on edge reuse.
`partition` proves the positive prefix length, context, cut and total length
for a fresh common-end split with strictly ordered starts and plain subtraction.

In the sibling Normalize projection, contiguous AMD64 IMarks determine spans
in one context. For a common end and aligned interior start, the same cut
and boring destination correspond to truncating the longer IRSB and setting
its next PC. That projection preserves prefix early exits and uses the
shorter IRSB's behavior. Graph migration may discard early edges or add
successors absent from that IRSB. The schedules and acceptance checks differ.
There is no cross-model simulation or Python equivalence theorem.
Function.normalize edits separate function transition graphs. LibVEX
optimization transforms lifted IR. Neither operation is implemented here.

## Reproduce

From the repository root with the pinned Lean binaries on PATH and Python 3
with NetworkX 3.2.1, run the following in Bash. The generator verifies the
whole source SHA-256 before executing just the two extracted methods with
identity-based node, architecture and index stubs and a real DiGraph.
It compares ordered nodes, index events, metadata, flag and labeled edge
membership or exception class. One missing-address warning is expected.
These executable checks are separate from the kernel proofs.

```bash
set -e
D=Silmaril/Machine/Ghidra/Varint/VexGhidra/Graph
P=Silmaril/Proofs/${D#Silmaril/}
export LEAN_PATH=$(mktemp -d)
mkdir -p "$LEAN_PATH/$D" "$LEAN_PATH/$P"
for m in "$D/Defs" "$P/Core" "$D/Thms"; do
  lean -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean"
done
leanchecker --fresh Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Thms
curl -fsSL https://raw.githubusercontent.com/angr/angr/v9.2.179/angr/analyses/cfg/cfg_base.py > "$LEAN_PATH/cfg.py"
python3 "$D/differential.py" "$LEAN_PATH/cfg.py" > "$LEAN_PATH/Test.lean"
lean -DwarningAsError=true "$LEAN_PATH/Test.lean"
```

## Checked output correspondence

Import `Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.ProjectionThms`
when the sibling Normalize modules are present. The bridge uses their public
header. `Graph.Projection.certify ctx fuel g src` runs both normalizers
(default emulated graph tag, ARM off) and returns the pair of outputs only
if the decidable observation and execution checks pass.

* `sound` identifies both actual outputs and proves `agrees`. Input and
  output each have unique graph starts and match in both directions on
  ordinary nodes, context, start, exclusive end and ordered IMark addresses.
  Graph insertion order may differ from block order. Every output span
  absent from the input has a constant 64-bit boring next PC at its end,
  a graph successor there and a matching boring edge with the prefix's
  last instruction address. Other edges and extra attributes are unchecked.
* `disjoint` transfers VEX separation to the accepted graph output.
* `result_iff` uses the checked rounds to equate attainability of each
  non-exhaustion VEX result for arbitrary mode, layout, PC, guest and state.
  Execution fuel can differ. Graph fuel counts groups and is independent.

This certificate is sufficient. It does not prove every aligned input
passes or assign execution semantics to graph paths. The kernel regression
`splitCheck` accepts [10,13) and [12,13), retaining marks 10 and 11 on
the prefix and linking it to 12. `residual` verifies two replacements
and a surviving unequal-end overlap with the flag set. The graph uses
stable insertion sort for kernel reduction, with quadratic worst-case cost.

With Normalize available, continue the Bash session above to build and
replay the bridge and both regressions. The checks print their axioms.

```bash
V=${D%/Graph}
Q=${P%/Graph}
C=${V%/VexGhidra}/Codec
for m in "$C/Memory" "$C/PCode" "$V/Vex" "$V/Normalize/Defs" \
  "$V/Normalize/Syntax" "$Q/Normalize/Core" "$Q/Normalize/Syntax" \
  "$V/Normalize/Thms" "$D/Projection" "$P/Projection" \
  "$D/ProjectionThms" "$P/ProjectionChecks"; do
  mkdir -p "$LEAN_PATH/$(dirname "$m")"
  lean -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean"
done
leanchecker --fresh Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Graph.ProjectionChecks
```
