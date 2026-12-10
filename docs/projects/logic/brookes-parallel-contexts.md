# Observations in Brookes parallel contexts

Import `Silmaril.Semantics.Brookes.Divergence.Context.Thms`. A
`ParallelContext Store A B` is a machine context with one hole whose result
type is `A`. The surrounding nodes are a finite nesting of shared-store
parallel compositions. Each sibling is an arbitrary machine at a fixed entry
control. A sibling may block, return or diverge. The context result type `B`
records the order of the product results. The control and result types use
common universes, chosen independently of the store universe.

`Machine.ParallelRefines` applies `Machine.ObservationsLE` after plugging both
machines into every such context. It compares completed open words and values,
productive families of raw visible prefixes, and visible prefixes with an
infinite silent tail. The two infinite observations quantify over all
initial stores. `Machine.ParallelEquivalent` requires both inclusions.

The empty context recovers `ObservationsLE`. To add a parallel sibling on
either side, put that sibling immediately around the hole and then apply the
original comparison in the resulting context. Transitivity gives replacement
of both branches. The proof uses the existing scheduler, including its
unfair runs. These results concern typed machine result interfaces. Soundness
of generated LetParIter equations and contexts with the hole under
sequencing, case or iteration remain open. [Definitions][defs] · [Theorems][thms]

## Why the context matters

`Machine.isolated_observations_counterexample` uses a Boolean store and two
machines with result type `Unit`. Both have finite bottom and no infinite run
in isolation, from either initial store. One machine is stuck immediately.
The other first requires `false` and writes `true`. Its second step also
requires `false`. In isolation the steps cannot follow each other on one
store.

The peer can take precisely one atomic `true → false` step before returning.
Starting at `false`, the second machine can run the following schedule.

| Step | Scheduled machine | Visible store edge |
| --- | --- | --- |
| 1 | Machine in the hole | `false → true` |
| 2 | Peer | `true → false` |
| 3 | Machine in the hole | `false → false` |

The machine in the hole then runs silently forever. The theorem checks that
this exact prefix followed by a silent tail is possible precisely from
`false`. With the immediately stuck machine in the hole, the peer can take
at most one step and the parallel machine has no infinite run from either
initial store. Thus mutual isolated refinement is strictly weaker than
contextual equivalence. This witness concerns generic machine observations.
A derivation in the generated
syntax would require separate evidence. [Counterexample proof][witness]

The peer fills a store gap between the two steps of a single branch. An open
execution model could retain those steps and their store requirements, and
treat the gap as an environment action. A rely condition would admit the
peer's reset, and its guarantee would expose the `true → false` transition to
the branch. This information is absent from the isolated infinite-run
observation. The contextual definition instead tests all parallel peers
directly, leaving a compositional open-execution characterization as a
separate problem.

## Check

```sh
make check CHECK_TARGETS='+Silmaril.Semantics.Brookes.Divergence.Context.Thms +Silmaril.Proofs.Semantics.Brookes.Divergence.Context.Axioms'
```

[defs]: ../../../Silmaril/Semantics/Brookes/Divergence/Context/Defs.lean
[thms]: ../../../Silmaril/Semantics/Brookes/Divergence/Context/Thms.lean
[witness]: ../../../Silmaril/Proofs/Semantics/Brookes/Divergence/Context/Counterexample.lean
