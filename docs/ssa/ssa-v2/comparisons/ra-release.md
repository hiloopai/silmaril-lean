# RA refinement when reads choose release writes

**[Neel Krishnaswami][notice]**, *ssa-v2*,
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions-par.md` §§9.5(a–c,g), 11.3, leaves a comparison of
the [original refinement order][orders] with closed trace inclusion open.
These **new Silmaril proofs** extend the [read-only comparison][reads].
They use **Yotam Dvir, Ohad Kammar and Ori Lahav** (DKL),
[*A Denotational Approach to Release/Acquire Concurrency*][esop],
[full version][full] §§5–7.

**Exact refinement implies concrete and abstract inclusion. Both
converses fail, even if the observer ignores the final reader.**
Here the program branches on acquire reads, then issues a finite list of
release writes and returns a value. All locations, payloads, the length
and the result may depend on the reads. The list may be empty.
The transfer covers interruptions at any location, including between writes.

## The test

Write `p` for the implementation and `q` for the specification.
Use namespace `SSA.RARelease`. The original order being tested is

```lean
(raW ℕ V).Refines (compile p) (compile q) (RADKL.compatible n V)
```

It quantifies over **every** part in the precondition and **every** compatible
frame. Keys below `n` own whole histories. Key `n` holds the reader.
[RADKL.Represents][packing] requires finite, causally well-formed rational
histories with disjoint intervals, a downward view and order-preserving
and reflecting numeric ranks at occupied endpoints. Extra cells are
allowed. Payloads and ground results have finite types and nominal
instances. The intermediate [plan][defs] is private control data with
discrete name action. The compiled write and return use the actual
payload and result instances. There is no change to the pinned machine.

[`refines_iff`][api] gives a necessary and sufficient test. For **each**
valid rational snapshot, downward starting view and exact evaluation of
the read prefix of `p`, the prefix of `q` must produce the same ordered
list of writes and result. Let `b` and `d` be their respective views at
that point.

| Chosen list | Required relation `Fits` |
|---|---|
| Empty | `d = b` |
| First write at `i` | `d i ≤ b i` and `d j = b j` at every other location |

The first write overwrites its own timestamp and publishes the complete
view. Every new message persists. `Batch.delta`, `Batch.sorted` and
`Batch.unique` recover the exact sequence by ordering those messages
by their strictly increasing published views. `exitsTo_iff` accounts for
nominal outcomes. `safe` excludes faults and divergence from these states.

## Consequences and limits

| Claim | Evidence |
|---|---|
| Global exact refinement transfers | [`prefix_included`][api] preserves the entire plan. [`refines_concrete`, `refines_abstract`][comparison] transport inclusion through closed bind with the selected releases. [`Traces.store`, `Rule`][traces] use §6.3 and Table 1 on general transitions. Abstract closure uses DKL's retroactive presentation (Lemma 7.4), as in the read-only comparison. |
| Pointwise tests can depend on clock gaps | [`Boundary.clock_boundary`][tests] uses the same false/true messages at times 0 and 2. Both programs write false. One returns true. The other must read true first to match it. With occupied slots 0 and 1 every write is later than both messages. With slots 0 and 2 the first program can write at 1. Even all frames of the compact packing miss this failure. |
| Global tests need only one packing per state | `test` and `spaced_iff` use twice the endpoint rank, probing the slot just after the pre-release coordinate. More strongly, [`one_packing_iff`][api] permits **any one** successful packing per valid snapshot and starting view. Its proof tests the subhistory of messages with published views at most `b`. It stays causally closed and retains the prefix evaluation. This argument requires the universal snapshot quantifier. |
| A message remembers an earlier read | [`Boundary.observable`, `histories_distinct`, `abstract_strict`][tests] compare writes to key 1 then key 0, with and without an unused read of key 0 first. DKL permits both directions. In every packing of the witness, one pinned run publishes the later key-0 coordinate at key 1. No run without the read matches the histories, even though the second write overwrites the reader's key-0 coordinate. |
| Positive transformation | [`Examples.one_key`][examples] introduces an unused acquire before a nonempty list of releases on one key, even under the exact order. `Examples.local_store` constructs a concrete local publication. |

The transfer uses the same release continuation on matching plans.
It does **not** identify numeric vacancies with rational free segments.
A common further computation can be attached by `Traces.Incl.bind`.
The comparison from a single refinement premise for arbitrary alternating
reads and writes remains open here. The compositional identification in
DKL Lemma 7.4 is cited. CAS, concurrent programs, allocation, loops,
maximality and full abstraction are outside the result.

## Public client

Build `lake build --wfail +Silmaril.SSA.RARelease.Examples`, then run
`lake env lean -DwarningAsError=true Client.lean` on the following.

```lean
import Silmaril.SSA.RARelease.Examples
open SSA SSA.RARelease SSA.RARelease.Traces
#print axioms refines_concrete
#print axioms one_packing_iff
#check Boundary.histories_distinct

example (v : Bool) (ws : List (Fin 1 × Bool)) :
    let p : Program 1 Bool Bool := .ret ⟨(0, v) :: ws, false⟩
    Incl (abstractDen (.ask 0 fun _ => p)) (abstractDen p) :=
  refines_abstract (Examples.one_key v ws false)

example : Incl (concrete Boundary.acquireSend) (concrete Boundary.send) :=
  Boundary.observable.1
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[orders]: ra.md#what-the-orders-compare
[reads]: ra-dkl.md
[esop]: https://doi.org/10.1007/978-3-031-57267-8_5
[full]: https://www.cs.tau.ac.il/~orilahav/papers/esop24full.pdf
[packing]: ../../../../../Silmaril/SSA/RADKL/Bridge/Defs.lean
[defs]: ../../../../../Silmaril/SSA/RARelease/Defs.lean
[api]: ../../../../../Silmaril/SSA/RARelease/Thms.lean
[traces]: ../../../../../Silmaril/SSA/RARelease/Traces/Defs.lean
[comparison]: ../../../../../Silmaril/SSA/RARelease/Traces/Thms.lean
[tests]: ../../../../../Silmaril/SSA/RARelease/Boundary/Thms.lean
[examples]: ../../../../../Silmaril/SSA/RARelease/Examples.lean
