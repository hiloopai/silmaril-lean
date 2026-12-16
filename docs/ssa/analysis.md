# Check a forward analysis

Use [Analysis.Defs](../../Silmaril/SSA/Analysis/Defs.lean) for producers and
[Analysis.Thms](../../Silmaril/SSA/Analysis/Thms.lean) for certified consumers.
The core uses only Lean. The optional memory and call adapters use
[SimpleProfiles](../../Silmaril/SSA/SimpleProfiles/Thms.lean), Silmaril's
interpretation of [Neel Krishnaswami's typed SSA](../../NOTICES/KrishnaswamiSSA/README.md).

## Try the file-size client

The [client](../../Silmaril/SSA/Analysis/FileSize/Tests.lean) runs both
validators, asks whether the accesses alias and executes the existing
[typed file-size body](../../Silmaril/SSA/SimpleProfiles/SQLite.lean).
The interpreter reads 42 at byte 88 and copies it to byte 128. The client
checks that reading the destination returns `some 42`.

```sh
lake build --wfail +Silmaril.SSA.Analysis.FileSize.Tests
lake env lean -DwarningAsError=true Silmaril/SSA/Analysis/FileSize/Tests.lean
```

The [example dispatcher](../../Silmaril/SSA/Analysis/FileSize/Defs.lean)
chooses source base 64 or 80. The leaf loads eight bytes at offset 24
and stores them through its second pointer. The destination is 128 at
entry and 144 after a successful copy. The loop carries the updated heap.
The input observation has type `Unit` before selection and `BitVec 64`
at the copy. One assignment describes the input, another the output.

`FileSize.sources_checked` and `FileSize.targets_checked` establish the two
facts independently. [FileSize.copies](../../Silmaril/SSA/Analysis/FileSize/Thms.lean)
uses both to prove that **every reached copy succeeds**, returns zero,
writes the old source value and preserves the source value. The initial
heap is arbitrary. The example graph is a harness around the leaf, with
no claim that SQLite itself follows this loop.

## Add an analysis

| Supply | Obligation |
| --- | --- |
| `Flow P` | Fix the concrete state type at each point, the initial states and every transition. Distinguish parallel edges and include branch guards, block arguments, effects and backedges in `step`. |
| `Domain F.State A` | Give inclusion `le` and concretization `holds` for the fact family `A p`. Prove weakening in the separate `OrderSound` instance. |
| `Transfer F A` | Supply a seed and edge transformers. Prove `Transfer.Sound` for every allowed concrete successor of a described state. |
| `Assignment A` | Propose facts manually, from another solver or with `propose`. The optional producer uses `Merge.join`, decidable point equality and a fixed number of edge sweeps. |
| `Edges F` and decidable inclusion | For executable validation, prove that the list covers the semantic edge type. `validate?` returns the unchanged assignment with evidence or `none`. |

The [checker](../../Silmaril/SSA/Analysis/Thms.lean) reflects two inequalities
in `Postfixed`. The seed must be included at entry and each outgoing transfer
must be included at its destination. Joins are checked separately against
**every** incoming edge. For infinite edge types, prove `Postfixed` directly,
or supply concrete entry and preservation proofs in `Checked`.

```lean
import Silmaril.SSA.Analysis.Thms

open Silmaril.SSA.Analysis

example {P : Type} {F : Flow P} {A : P → Type}
    [Domain F.State A] [OrderSound F.State A]
    {T : Transfer F A} {x : Assignment A}
    (valid : T.Sound) (ok : Postfixed T x)
    {p : P} {s : F.State p} (r : Reachable F p s) :
    Domain.holds p (x p) s :=
  reachable_sound (ok.checked valid) r
```

The proof is induction on a finite prefix. It covers length zero and
arbitrarily many trips around a loop. It needs neither monotonicity nor
convergence of a producer, nor a least solution. A short budget can fail
validation. The checker cannot detect a missing transition in the *model*.
Connect an IR's actual executions to `Reachable` and prove progress
separately where needed.

## Combine facts and ask questions

`Observed read` tracks a typed projection. `Values.known xs` allows members
of the list, including no values for an empty list. `unknown` allows every
value. `map` abstracts a deterministic operation. At a control-flow join,
`join_allows` gives the **union** of possible values. To use independently
checked premises simultaneously, `hx.and hy` gives their **conjunction**
on the same flow. `Checked.query` takes a local implication and reachability.
Neither premise disappears when applying a query.

[Memory.alias](../../Silmaril/SSA/Analysis/Memory/Defs.lean) checks all
candidate pairs for two typed accesses using the invocation's
[grants and absolute half-open windows](../../Silmaril/SSA/SimpleProfiles/Defs.lean).
`noAlias` requires two nonempty finite lists, non-null bases, no 64-bit
overflow, a single covering read or write grant per access and disjoint
windows. [Memory.reachable_noAlias](../../Silmaril/SSA/Analysis/Memory/Thms.lean)
consumes checked pointer observations. Use `noAlias_sound` with membership
at the selected point for heterogeneous observations. Missing information,
lost correlations, overlapping bytes or failed guards can yield `mayAlias`,
which proves nothing about overlap or permission. This is a sequential
byte-heap query. It establishes no C provenance, lifetime, concurrency or
[LLVM parameter attribute](https://llvm.org/docs/LangRef.html#parameter-attributes).

[Calls.flow](../../Silmaril/SSA/Analysis/Calls/Defs.lean) uses the remaining
wrapper tree as the point. Each typed reply selects a continuation. Each
step must account for the full handler trace and post-state, including
when the result is ignored. [Calls.framed](../../Silmaril/SSA/Analysis/Calls/Thms.lean)
reuses the CallsABI frame outside the write set. For a possible write,
forget the old fact or justify a new one. `returns_sound` connects the
certificate to every successful `Tree.runCalls` execution. It does not
guarantee that a handler returns or describe its internal steps.

## Cambridge sources and further reading

The [course port](https://github.com/hiloopai/silmaril-lean/pull/6) includes
[abstract interpretation](../../Silmaril/Courses/Cambridge/OptimisingCompilers/AbstractInterpretation.lean),
[points-to analysis](../../Silmaril/Courses/Cambridge/OptimisingCompilers/PointsTo.lean)
and [liveness](../../Silmaril/Courses/Cambridge/OptimisingCompilers/Liveness.lean).
The [course adapter](../../Silmaril/Courses/Cambridge/OptimisingCompilers/CheckedAnalysis.lean)
uses `Sign.add_sound` on an unbounded loop and `Stmt.exec_inv` on graph
edges. Every constraint solution covering the edges works, including
Andersen's least solution and Steensgaard solutions. Its disjointness
test excludes a common non-null location in the course store, where null
dereferences do nothing. The SSA library never imports the course.

For monotone lattice equations, least solutions and iteration, use the
existing [dataflow framework](../../Silmaril/Semantics/Dataflow/Framework.lean)
and [iteration results](../../Silmaril/Semantics/Dataflow/Iteration.lean).
See Grosser and Jones, [Optimising Compilers](https://www.cl.cam.ac.uk/teaching/2425/OptComp/)
§§2–3, 11 and 18, Kildall (1973) and Cousot and Cousot (1977).
The [bibliography](../../references.bib) records sources and artifact hashes.

## Verify

The [audit](../../Silmaril/Courses/Cambridge/OptimisingCompilers/CheckedAnalysisAudit.lean)
checks transitive assumptions against the [standard allowlist](../../policy.toml).
The leaf includes the [alias regressions](../../Silmaril/SSA/Analysis/Memory/Tests.lean)
and the runnable client. The interpreter smoke test supplies no proof evidence.

```sh
audit=Silmaril.Courses.Cambridge.OptimisingCompilers.CheckedAnalysisAudit
make check CHECK_TARGETS="+$audit"
lake env leanchecker --fresh "$audit"
node tests/ssa/krishnaswami/check_docs.cjs
python3 tests/ssa/krishnaswami/check_current.py --indices
```
