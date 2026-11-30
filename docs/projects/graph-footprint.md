# Linking named graph ports

Import `Silmaril.Semantics.GraphFootprint.Thms` for finite CFG and call-graph
cuts. Both use `Footprint.Rows` as their topology. A receipt selects a
requirement row from the left input and an export row from the right. Their
resolution keys must agree. The role and phase policy checks the selected
receipt, and `link_iff` expresses the result using `Footprint.Resolution`.
Thus every binding's key belongs to `Keys.Shared` by `Resolution.shared`.
Use `linkOn` to observe this relation on objects carrying additional data.

A witness uses a `Rows.Join` with the same validity profile for both inputs,
their union and the linked output. The requirement names of the union are
unique, and each name is selected at most once. `consumed_iff`, `remaining_iff`,
`export_iff` and `wire_iff` specify which endpoints disappear and which edges
and ports remain. Installed edges append in binding order. Members,
definitions and resources come from the row join. The relation models one
ordered consumer-to-provider step.

- A CFG entry names an internal label. A CFG exit names a boundary label and
  lists its incoming sources. Binding redirects those arcs to the selected
  entry and consumes both port declarations. Surviving exit aliases still
  contribute their own arcs. `CFG.flat` observes the graph at a chosen root.
  A new `LabelCover` of that graph justifies `CFG.flatten_lift`.
- Call graphs reuse `CallComponent.Import` and `CallComponent.Entry`. An
  exact import binds at its declared caller and site, to its declared target.
  The selected entrance must accept that site. Ambient entrances and entrances
  with a residual import at their site stay visible. Open imports stay in the
  boundary and contribute to the potential call graph. Installed wires record
  concrete site-to-target edges. `CallGraph.potential_iff` characterizes
  adjacency between graph members by installed wires and exact or open
  imports. An open import admits every member as a potential target.

For dominance, import `Silmaril.Semantics.CallDominance.Thms` separately. Check
`CallDominance.DominatorTree` against the potential graph rooted with
`CallDominance.withRoot (CallGraph.graph g kind).Potential (CallGraph.entrances g)`.
To transfer a tree between rooted relations, supply edge inclusion,
reachability agreement and bypass reflection to
`CallDominance.UpperBound.dominatorTree_iff`. See the
[call-graph dominance guide](call-dominance.md).

Import `Silmaril.Semantics.GraphFootprint.FunctionBag.Thms` for checked
FunctionBag joins. With a left-to-right assignment of the selected ports and
the abstract policy's receipt checks, `bag_link` proves that the adapter's
output rows equal those of the existing checked flattening. The projection
header provides `Shape.dispatchCFG` and `Shape.callGraph` on that result. The
bag's ABI, effect and placement obligations come from its existing checker.

The relation concerns declared graphs and interfaces. Each tree certificate
is tied to the graph checked by its own premises.

## Checks

```sh
lake build --wfail +Silmaril.Semantics.GraphFootprint.FunctionBag.Thms \
  +Silmaril.Proofs.Semantics.GraphFootprint.Examples
```

Replay the seven adapter modules from the built objects. The command stops
at the first replay failure.

```sh
(
  set -eu
  for module in \
    Silmaril.Proofs.Semantics.GraphFootprint.Basic \
    Silmaril.Proofs.Semantics.GraphFootprint.Examples \
    Silmaril.Proofs.Semantics.GraphFootprint.FunctionBag \
    Silmaril.Semantics.GraphFootprint.Defs \
    Silmaril.Semantics.GraphFootprint.Thms \
    Silmaril.Semantics.GraphFootprint.FunctionBag.Defs \
    Silmaril.Semantics.GraphFootprint.FunctionBag.Thms
  do
    LEAN_NUM_THREADS=1 SILMARIL_REPLAY_MODULE="$module" \
      lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
  done
)
```

The examples check a redirected CFG with a rooted region tree and label
cover, and a linked call graph with an open import that contributes a
potential self-edge. The call graph has an independently checked exact
dominator tree.
