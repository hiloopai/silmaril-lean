# Call-graph component views

Import `Silmaril.Semantics.CallComponent.Thms` for the cut and assembly
theorems and `Silmaril.Formats.Dasl.CallComponent.Thms` for the document
checker. The adapter uses `Graph Node Site Kind` at a fixed scope. It takes
the node inventory and the caller, site, kind, target mode and listed targets
from a base graph of shape
`["silmaril/call-graph/v1", [[digest, model, scope], nodes, sites]]`.
The adapter requires unique node identifiers and unique `(caller, site)` keys.
A finite site with an empty list admits no targets. An open site with an
empty list admits every target.
The client supplies the graph identifier and its corresponding typed graph.
[Definitions](../../../Silmaril/Semantics/CallComponent/Defs.lean)

## Site records and induced views

`Graph.Admits` models potential call events with their caller, site, kind and
target intact. `Component.Internal` restricts both endpoints to the component
members, preserving the site's full admission rule. `Graph.Potential` projects
this relation to adjacency on the inventoried nodes. For example, two call
sites from `a` to `b` become one adjacency pair. At the cut they can require
different named imports, and an actual event at either site must still match
its call kind. The topology checker uses adjacency because ordering depends
only on endpoints. This follows the existing distinction between witnessed
function events and their projected may graphs.
[Function relations](function-relations.md)

| Row | Obligation |
| --- | --- |
| Named entry with caller and site | Offers an export to a graph call from outside the component. Each such site needs an entry for every admitted member target. |
| Named entry with absent caller and site | Offers an ambient entry. Covering a model's external entry events requires a client-supplied entry inventory. |
| Named import with a target | Records a listed target outside the component, even when that target is outside the graph inventory. |
| Named import with an absent target | Records an inside open site. This obligation remains even when every listed target is internal or the site emits no observed event. |

`lift_events` assumes a partition of the node inventory, coverage of every
actual call's caller, local admission for inside-to-inside calls and outgoing
obligations for all other calls from those callers. It proves that every
actual event is graph-admitted. A crossing to an inventoried target also
reaches a named entry in its distinct owning component. A crossing to an
uninventoried target has the source import obligation. `lift_open_imports`
preserves open site obligations independently of observed events.
`invariant_along_calls` composes local and crossing preservation along finite
traces of call steps, so the argument applies to recursive components. Any
other kinds of execution steps need their own preservation proofs.
[Theorems](../../../Silmaril/Semantics/CallComponent/Thms.lean)

## Structural certificates

- The reflected topological-order checker requires exactly the graph nodes,
  including isolated vertices, and strict rank increase on every supplied
  edge. It scans vertices and edges without enumerating paths.
- A singleton with no self-loop is acyclic. A singleton with a self-loop
  is recursive. More generally, SCCs are the classes of mutual reachability.
  `condensation_acyclic` proves that contracting the exact classes yields a
  DAG, and `same_scc_iff_eq_of_acyclic` proves that acyclic graphs have
  singleton SCCs. A topological order of candidate blocks certifies their
  quotient edges only. Exact SCC membership also needs the mutual
  reachability evidence.
- On an open site, the unlisted targets include every inventoried node still
  possible under the chosen model. In this adapter the bound is unconstrained,
  so an inventoried caller is itself a potential target even if the site's
  listed targets are empty. A topology proof for a narrower graph needs a
  separate target-bound proof. Paths that leave the graph inventory and
  re-enter through callbacks require an extended graph or an environment
  model with its own coverage proof.
- A parent tree can present nested regions. A dominator tree needs all
  admitted entrances and reachability of the nodes being described. A
  fully covered multi-entry view can add a fresh synthetic root with edges
  to every entry and use the existing rooted dominance API. The component
  checker gives parent IDs the role of presentation metadata.
  [Rooted graph API](../../../Silmaril/Automata/Graph/Thms.lean)
  [Rooted call-graph dominance](call-dominance.md)

## DASL value format

```text
["silmaril/call-component/v1",
 [graphId, componentId, parentIdOrEmpty, members,
  [[name, internalTarget, externalCallerOrEmpty, siteOrEmpty], ...],
  [[name, internalCaller, siteId, targetOrEmpty], ...]]]
```

Identifiers are provisional strings and absent fields are DASL `null`.
An entry has a caller and site together or two nulls. `decode_encode` proves
the value-level round trip. `readChecked_spec` characterizes acceptance as
successful decoding, an exact match with the supplied graph ID, a valid graph
inventory and a valid component cut. The checker accepts an already-decoded
DASL value. Byte decoding, content addressing and parent-tree validation
belong to the caller or a separate adapter. A graph ID or the base document's
digest identifies data. Executable call coverage still needs evidence tying
the modeled events to the graph.
[Codec and checker theorems](../../../Silmaril/Formats/Dasl/CallComponent/Thms.lean)

## Replay

The fixtures check a recursive pair, open ingress to an unlisted member,
rejection of missing exact and open ports, an open call to an unlisted
external target, an incorrect graph reference, and topology certificates for
recursive, acyclic, reversed and incomplete cases. The replay driver checks
the eight named modules against their loaded imports.
[Lean examples](../../../Silmaril/Formats/Dasl/CallComponent/Examples.lean)

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Dasl.CallComponent.Examples'
for module in \
  Silmaril.Semantics.CallComponent.Defs \
  Silmaril.Proofs.Semantics.CallComponent.Basic \
  Silmaril.Proofs.Semantics.CallComponent.Topology \
  Silmaril.Semantics.CallComponent.Thms \
  Silmaril.Formats.Dasl.CallComponent.Defs \
  Silmaril.Proofs.Formats.Dasl.CallComponent.Codec \
  Silmaril.Formats.Dasl.CallComponent.Thms \
  Silmaril.Formats.Dasl.CallComponent.Examples
do
  SILMARIL_REPLAY_MODULE="$module" LEAN_NUM_THREADS=1 \
    lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean || exit
done
```
