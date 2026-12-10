# Rooted call-graph dominance

Import `Silmaril.Semantics.CallDominance.Thms`. `Reachable` is the reflexive
transitive closure of the supplied edge relation. `Dominates edge root a b`
requires `b` to be reachable and `a` to occur on every finite walk from `root`
to `b`, including both endpoints. Walks may revisit vertices, so the same
definition applies to recursive calls. `DominatorTree edge root parent`
requires strict ancestry to agree with strict dominance. It entails an
acyclic parent relation rooted on the reachable vertices, with no parent for
the root or unreachable vertices. A component document's parent field
describes component nesting. [Lean API](../../../Silmaril/Semantics/CallDominance/Thms.lean)

## Entrances and open sites

`withRoot edge entries` adds `none` as a fresh root on `Option Node`, with one
edge to each `some` entrance. `UpperBound.withRoot` requires inclusion of both
internal edges and entrances. For a scoped subset, `restrict` keeps calls
between members and `entrances` includes both ambient arrivals and crossings
from outside. A walk that leaves and re-enters contributes a new in-scope
suffix at its re-entry target.

`componentView` uses the named entries and `Component.Potential` from the
checked call-component cut. Rows of every kind contribute edges, including
rows with kind `unknown`. Every open site contributes all its in-inventory
destinations that lie in the component, including unlisted targets. The
`component_upperBound` theorem requires the validated cut, coverage of actual
internal calls, named ambient entries for external arrivals, and a potential
call or a covered ambient arrival for every crossing. An out-of-inventory
callback can use the ambient premise when its target is covered there.
Linking imports to exports across components is a separate structural check.
[Call-component cut](call-component-views.md)

For the SQLite join, `decoded_refines` supplies scoped call-event coverage
under the existing artifact and Open9 hypotheses. A client applying dominance
must supply the projected edge relation, entrance inventory and coverage for
that scope. To transfer the result to execution traces, the client also needs
to relate their in-scope suffixes to rooted walks. The checked DASL graph
identifies a particular graph and target policy for the two-window scope.
[SQLite join](../databases/sqlite-varint-dasl-join.md)

## Changing the edge relation

`UpperBound narrow wide` composes on a fixed carrier. `UpperBound.dominates`
transfers dominance from `wide` to `narrow` given reachability in `narrow`.
`UpperBound.dominates_iff_bypasses_reflect` characterizes agreement at a
reachable target: every bypass admitted by the upper relation implies the
existence of a bypass in the narrower relation. A bypass in the narrower
relation disproves dominance in both. A bypass in the upper bound alone can
come from a spurious edge or entrance. `UpperBound.dominatorTree_iff` transfers
the exact tree in either direction for the same parent function, given the same
reachable vertices and bypass reflection at every reachable target.

The checked cyclic example adds an open-site shortcut and loses dominance
while preserving the entire reachable set. A second example adds an entrance
with the call edges fixed.
[Lean examples](../../../Silmaril/Semantics/CallDominance/Examples.lean)

## Replay

```sh
lake build --wfail +Silmaril.Semantics.CallDominance.Examples
make check CHECK_TARGETS='+Silmaril.Semantics.CallDominance.Examples'
(
  set -e
  for module in \
    Silmaril.Semantics.CallDominance.Defs \
    Silmaril.Semantics.CallDominance.Thms \
    Silmaril.Semantics.CallDominance.Examples \
    Silmaril.Proofs.Semantics.CallDominance.Basic; do
    SILMARIL_REPLAY_MODULE="$module" lake env lean -DwarningAsError=true \
      tools/compiler-explorer/Replay.lean
  done
)
```
