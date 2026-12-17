# When a round can disclose a forgotten name

A round releases a lock. A sibling can now open a second lock and read
a pointer. Did a thread of the round have to receive that name first?
**Yes, if the second payload was last written by the round and its
formula does not mention the name.** Receiving the round's own earlier
deposit does not count. The receipt is in the original execution,
possibly by a different descendant. The conclusion holds at the cut
where the route opens, even if the sibling never takes it.

**Neel Krishnaswami** proposed (NI), (E2) and repair before disclosure
in *ssa-v2*, `notes/concurrent/refinement.md` §4.15, third reading
at `6c4d10a5469c7167da77163bcb62081540d55578` (lines 3846–3879).
His amendment at `ff77e904` (lines 3860–3864) proposes changing the
outside deposits and initial storage. At `ddf4dcc1` the section
“Unif: in Lean” distinguishes the clean-table `round_given_apart`
from the amendment. The machine, order and token laws are his.
See the [source notice][notice]. The criterion, test and proofs below
are Silmaril extensions to the historical SC pool. They use its
ordinary `acquire` node and do not claim a port to a separate
`acquire₁` rule.

## What is learned at a cut?

Import [`Silmaril.SSA.OfferNI.Thms`][api] and open `SSA.Pool.OfferNI`.
The [definitions][defs] use the native steps and moves.

- `Trail` records the private turns and public events of a finite
  interleaving. `record` and `Trail.logged` preserve both lists.
  At the cut, membership in `K` marks **pool-written** free or stopped
  holdings. An acquire ends a holding. A later release starts another,
  even with identical contents. Marks on vacant slots have no meaning.
  `Trail.origin` locates the exact payload in a pool write, the
  initial table, or an outside letter for that slot.
- `Visit.input w` requires an actual join, acquire or destroy of an
  **external** holding containing `w` whose formula omits `w`.
  The actor, node, slot, formula and private successor are recorded.
  `Visit.took` and [`Turn.received`][receipt] place `w` in that
  actor's part. Scheduler knowledge alone is insufficient.
- `round_protected` gives such an input in the prefix or
  `Protected w K σ g` at its endpoint. The latter has two tests.

| Test | Consequence in the absence of input |
| --- | --- |
| `move` | Any fitting outside move collecting a result omits `w` from the whole label, including id, value, part and run token. Any acquire, destroy or join of a pool-written payload with a formula omitting `w` also receives no `w`. |
| `chain` | At the end of **any** finite chain of acquisitions and joins, the terminal holding already exists at the cut. The formula's support is in the outside part's **token support at the cut**. If a pool-written payload contains `w`, its formula must mention `w`. |

These tests do not require the original observer to offer the moves.
The [counterexample to literal (E2)][gate] still applies. The round
writes the handle in the first lock. The name in the stopped thread
behind it was there from the start. An outside read of such a cache
need not imply any input to the round.

## Hypotheses and use in scripts

Use the [full standard round premise][square], a reservation `D`
containing the parameters, a supported state `x` and an entry
`(x,p)` in the supported source invariant. Reserve `w` in `D`
and exclude it from the parameters, the projected state, the part,
the id and the run-token formula. The native `Start` requires a
named observer and supported table and observer state. Supply initial
fit and the trail from the **mapped** source. The observer may know
`w` initially. There is no restriction on earlier letters, caches,
forks or results. The more general `leR_protected` takes one direction
of the uniform run order, persistent actions, no invention, a
permitted stop and a target whose private side omits `w`.

For a set of forgotten names, `payload_agree` compares two renamings
on every accessible pool-written payload. On the names supporting the
cut, require agreement outside the forgotten set, on actual inputs
and on the current outside tokens. For `result_agree` the token
condition is unnecessary. The [release client][release] applies both
tests simultaneously. `before_send` puts an input strictly before
the last private turn if that turn learned only names it made, as
for a release, stop or return. The theorem does not say that earlier hidden deposits must
follow a receipt.

**Limit for a suffix.** This gives agreement on offers at every
such cut. It does not choose one replacement schedule for all cuts,
give the observer a share for [live repair][swap], or authorize new
moves in the original script. External payloads still have to be
tracked. Joining the successive [scripts][scripts] and unrestricted
uniformity remain separate problems.

## Why the test works

In a second start, reserve one name fresh for the finite prefix.
[Substitute][swap] it in external holdings whose formula omits
`w`. Keep addresses, tokens and all rigid formulas. Up to the
first external input the same private actors can still take the
same parts, including their own writes. Around each outside
transfer the test can change heap values quietly and restore the
original frame. Its memory remembers both names. It can therefore
follow even an observer that took an edited cache and later
redeposited the original pointer.

Finite coverage matches the edited word literally. On the target a
token naming a rigid formula is needed to read its payload. A first
private receipt from such a formula is impossible, and the test
cleared all other external supplies. Thus no target step can put
`w` in a flexible slot or a result. A corresponding source output
would survive the edits and contradict coverage. Only the finite
test uses the extra moves and the stand-in.

## Reproduce

The [cache client][cache] takes the same cell twice and distinguishes
the first receipt from self-reacquisition. It also locates an input
before an actual outside join of a valid lookup's output. The
[gate client][race] classifies both slots of the original race.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.OfferNI.Thms +Silmaril.SSA.RoundNames.CachedName.Thms +Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms'
for f in tests/ssa/OfferNI/*.lean; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f" || exit 1
done
lake env lean -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean 0 OfferNI
LEAN_NUM_THREADS=1 lake env leanchecker --fresh Silmaril.SSA.OfferNI.Thms
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/OfferNI/Thms.lean
[defs]: ../../../Silmaril/SSA/OfferNI/Defs.lean
[square]: ../../../Silmaril/SSA/RoundDisclosure/Defs.lean
[receipt]: ../../../Silmaril/SSA/RoundNames/Receipt/Thms.lean
[gate]: ssa-round-disclosure.md
[swap]: ssa-payload-swap.md
[scripts]: ../ssa-v2/comparisons/pool-scripts.md
[cache]: ../../../tests/ssa/OfferNI/Cache.lean
[race]: ../../../tests/ssa/OfferNI/Gate.lean
[release]: ../../../tests/ssa/OfferNI/Release.lean
