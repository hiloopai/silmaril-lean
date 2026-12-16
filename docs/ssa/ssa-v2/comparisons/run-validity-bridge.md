# When do the three stop conditions agree?

[**Neel Krishnaswami**][notice], *ssa-v2*, decision 67 at
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f` in
`notes/lab-assertions-fork.md` and `notes/concurrent/invariant-safety.md`
§§1.1, 3.2, 4. **The partial calculus has the same direct and
institutional triples under all three readings.** For arbitrary indexed
posts this equivalence holds under W1, including on the standard heap.

The [decision 67 guide](run-validity.md) covers Silmaril's interpretation
at that revision. Krishnaswami's local fault and G1–G4 already belong to
[e62cbca4](refinement-e62cbca4.md). The later source
`6e048a653d77c3682827cb4f9676d39c2986063a` has the same Lean tree as
`32d523216287e5f796ea89c713aa97c9a633a2fc`. Krishnaswami's
[`PoolValid` and `PoolValidSafe`][port] under `lean/SSA/SC/Thread/`
give H1 and H2. The new Silmaril comparisons below use those proofs.
Import `Silmaril.SSA.Refinement.RunValidityBridge.Thms` and open
`SSA.Refinement.RunValidity.Bridge`.

## Comparing predicates

All three quantify over the same named, fitting starts and reachable
prefixes. They require support of the tree, exclude local faults and
check every outbox entry for its owner and its return post. The
[fault equivalence](localoutcomes.md) uses
`Pool.LocalOutcomes.lfault_iff`. The stop post is tested as follows.

| Predicate in SSA | When the principal's part must satisfy the stop post |
|---|---|
| `Refinement.Outbox.Valid` | At a live stop, for every larger knowledge set |
| `SC.Pool.ValidRuns` (also `Pool.ValidRuns`) | At a live stop, for the current knowledge |
| `Refinement.RunValidity.ValidRuns` | After an actual stop, at the end of every finite suffix |

| [Comparison][source] | Conditions |
|---|---|
| `of_outbox`, `to_event` | Top to middle to bottom, unconditionally |
| `monotone_iff_outbox` | Middle and top agree if the stop post grows |
| `fixed_iff` | Middle and bottom agree for a fixed stop post, even if the return post depends on names |
| `source_iff_event`, `source_iff_outbox`, [`event_iff_outbox`][names] | All three agree under W1, with neither post assumed monotone |

### Why the historical test follows

A suffix can change the knowledge or consume a deposit. Instead of
trying to reconstruct the stop from its endpoint, [`extend`][defs]
allows an unmarked quiet move from an observer state to itself.
[`named`, `start` and `lift`][names] preserve the original names
and let the new environment replay the prefix up to the live stop.
If the suffix ends at L, then L contains the old knowledge and the
support of the whole heap at the stop. `enlarge` learns precisely the
remaining names, all fresh. The same part is still live at L, so
Krishnaswami's `OkAt.stop` applies there. This uses validity beside
**every** named environment.

W1 says the support of a joined heap equals the union of the supports
of its parts. It keeps the whole heap's names known at each prefix.
The same quiet move can then reach *any* larger knowledge set.
`stop_same` takes a legal stop step without further growth. Testing
its empty suffix recovers the top row. There is no fairness premise
or claim about the next step of a fixed scheduler.

## H1–H4 and typing

* **H2.** `safety_to_event` applies Krishnaswami's
  `Machine.SafeDRev.validRuns` with both posts monotone.
  [`stop_iff`][stop] gives a sharp test for an immediate stop if there
  is a fitting admissible start at the initial index. Besides support,
  the post must accept the part at *every* larger index.
  [`shrinking_stop`][examples] refutes H2 without stop growth even
  with a fixed return post. A token permits the deposit of a zero
  cell, but the post rejects one extra known name. The [client][client]
  uses `IndexedPosts.fixed_count` for failure without return growth.
* **H3.** [`fixed_down` and `independent_down`][posts] use the
  released safety-based order and a growing stop post. The latter
  uses W1 and insensitivity to extra names on supported results.
  The client applies `hidden_count` to refute unrestricted transfer
  even for monotone returns. On the [no-fault domain][domain],
  `down_iff_stops` and `fixed_down_iff_stops` identify the exact
  remaining obligation below. The bridge does not infer matching stop
  histories from finite coverage.
* **H4.** [`n5`][examples] gives the source triple for the original
  zero cell while the fixed wide fork annotations fail its safety
  test. [`ro_inv`][posts] preserves the entry part on return for a
  semantic read-only program with a fixed stop predicate.
* **Abstraction.** [`part_eq` and `meaning_eq`][contracts] identify
  the entire holding relation and the native meaning, respectively.
  No W1 is needed because the principal stop post is empty.
  [`region_typing_iff` and `label_typing_iff`][api] retain the effect
  conjunct. [`program`][examples] specializes the standard
  allocation, child write, join, read and free derivation.

The [earlier soundness theorem](run-validity.md) uses an effect algebra
carrying its action proofs. B2′ separates those obligations as
`CEffAlg.ActValid` in `lean/SSA/Generic/Calculus/Conc/EffGen.lean`.
The [graded judgment adapter](graded-run-validity.md) proves soundness
with this premise and agreement with the earlier bundled judgments.
The notes correction at `6e048a65` records that premise. Equality of
triple readings does not prove action validity, O4 laws for run-only
premises, new total rules, or adequacy for the erased or RA scheduler.

## Reproduce

```sh
root=Silmaril.SSA.Refinement.RunValidityBridge.Examples
lake build --wfail "+$root" +Silmaril.SSA.Refinement.IndexedPosts.Thms
for test in Client Audit; do
  lake env lean -DwarningAsError=true "tests/ssa/run-validity-bridge/$test.lean" || exit 1
done
lake env leanchecker --fresh "$root"
make check CHECK_TARGETS="+$root"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[port]: ../krishnaswami-validity.md
[defs]: ../../../../Silmaril/SSA/Refinement/RunValidityBridge/Defs.lean
[names]: ../../../../Silmaril/SSA/Refinement/RunValidityBridge/Names.lean
[source]: ../../../../Silmaril/SSA/Refinement/RunValidityBridge/Source.lean
[stop]: ../../../../Silmaril/SSA/Refinement/RunValidityBridge/Stop.lean
[posts]: ../../../../Silmaril/SSA/Refinement/RunValidityBridge/Posts.lean
[domain]: ../../../../Silmaril/SSA/Refinement/NoFault/Posts/Thms.lean
[contracts]: ../../../../Silmaril/SSA/Refinement/RunValidityBridge/Contracts.lean
[api]: ../../../../Silmaril/SSA/Refinement/RunValidityBridge/Thms.lean
[examples]: ../../../../Silmaril/SSA/Refinement/RunValidityBridge/Examples.lean
[client]: ../../../../tests/ssa/run-validity-bridge/Client.lean
