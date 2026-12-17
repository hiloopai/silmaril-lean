# What can a chain of takes disclose?

[Neel Krishnaswami][notice] proves the [original chain statement][s4]
at `12a1dcfa`, conditional on [partial equivariance for a known
name][pe]. The proof follows the **given run**. It includes a finite
sequence of fitting takes after that run and a final probe. This guide
also covers his next two revisions of the forward simulation. It
separates the proof of the chain statement from the obligations that
use it.

```lean
module
import Silmaril.SSA.KrishnaswamiForwardChain.Thms

#check SSA.V12a1dcfa.SC.Pool.chain_script
#check SSA.V12a1dcfa.SC.Pool.givenChainOk_of
#check SSA.Ve0e5f17e.SC.Pool.FwdAt.names
#check SSA.Vc44d1a9d.SC.Pool.FwdAt.heap
#check SSA.Vc44d1a9d.SC.Pool.fwdStartOk
#check SSA.Vc44d1a9d.SC.Pool.fwdMoveOk_of
#check SSA.Vc44d1a9d.SC.Pool.Comparison.allNames_iff
```

## Follow the proof

Fix a name `u` known initially, outside a set supporting the comparison
tree, the initial part and the optional token, and containing the thread
ID. Assume the model laws `PEHyp`, the refinement on runs `LeR`, the
start, stop condition and fit in [`GivenChainOk`][statement]. The
source runs beside a named environment. A pool step changing an
observer-side table entry cannot take a part mentioning `u` from that
entry. Observer moves are unrestricted by this extra test.

After that run, each take in the chain is an acquire, destroy or join
with a fitting successor. Pool-side sets retain exactly the previously
pool-side entries left unchanged. The final move takes from the pool
side and fits. It may also collect a result. **The name `u` is absent
from the given names of this last label.**

Krishnaswami's [proof][result] uses the following [lemmas][lem].

1. `dark_replay` replays the run with its actual observer history in
   the system `sdDark`. It retains the sides of the table.
2. `take_rec_ok` and `Script.Ok.pre_snoc` let `chain_script` append
   the takes. They need not have been moves of the original observer.
   The script admits every prefix of the extended history.
3. Pick a fresh partner outside the final known set. `stepFix_of_dark`
   handles pool steps under the swap. `dark_cut` rules out the first
   observer move that would cross the cut, using `probe_false` under
   `PEOkKn`. Apply `probe_false` once more to the final probe.

The [single-receipt theorem][pe] only supplies a path to the endpoint
through a receipt. The chain proof uses the more precise cut lemma.
Silmaril's [join client][takes] constructs a nonempty chain with a
stopped thread and a real heap payload, then replays it under a
script. This part of the argument needs no `PEOkKn` hypothesis.

## Three editions

The names shared with the [earlier S4 edition][s4] keep their first
owners. Each row lists the prefix under
`Silmaril.SSA.KrishnaswamiForwardChain` and the name table for the five
source modules at that revision.

| Revision | Narrow import suffix | Change |
| --- | --- | --- |
| [`12a1dcfa`][first] | `.Thread.PoolLazyS4Chain.Thms` | Nine proofs in `SSA.V12a1dcfa.SC.Pool`. The conclusion still belongs to `SSA.V79f482db.SC.Pool`. |
| [`e0e5f17e`][second] | `.Support.PoolLazyS4.Thms` | A finite support with known images, an empty real rest outbox and restricted agreement of renamings. |
| [`c44d1a9d`][third] | `.Phase.PoolLazyS4.Thms` | A real phase test, an additional entry premise, and a heap comparison stable under omission of equal slots. |

For either later edition import its `PoolLazyFwdStart.Thms` for entry
and `PoolLazyFwd.Thms` for the three-case move theorem. The umbrella
includes both and the independent comparisons.

### Names

The real known set can contain unused names. At `e0e5f17e` a subset
must support **both** the real pool and the state of its observer.
The lazy side must know the images of that subset. On a transition
the new permutation must agree at every previously known real name
whose old image was known on the lazy side. This includes such names
outside the chosen support. `restOut` requires the real rest's outbox
to be empty.

### Phase and heap

At `c44d1a9d`, `gKnown` puts the permanently fixed names in the real
known set. Before the round result is taken the real rest has no
thread, the lazy state is a start state and its displayed part is
the liberal environment's part. Entry now requires this equality.
After collection the real rest has a thread, the round has no result,
and the backward invariant holds. The step tests the real rest before
the step. A move preserves nonemptiness of that rest and tests the
round's outbox against the rest **after** the move.

The [heap clause][relation] quantifies over a finite set of slots
where the renamed real and lazy parts agree. Omit this set from both
products of table and environment slots before comparing which heaps
can join. A take can remove a common part. Compatibility with the
whole product alone need not give compatibility after removal.

## Independent comparisons

Silmaril's [comparison API][compare] lives in
`SSA.Vc44d1a9d.SC.Pool.Comparison`.

- `supportedState` projects the phase relation to the support relation
  by choosing the empty omission set and forgetting phase information.
- `widenKnown` enlarges only the real known set.
- `allNames_iff` identifies exactly when this same related pair also
  satisfies the earlier `79f482db` relation.

The [standard-heap client][examples] starts with known names
`{0, 1, 3}` and adds only `2` on the real side. The identity
permutation still works under the new test. The old relation would
require `2` in the lazy known set. This compares states at a fixed
permutation. It makes no reachability or simulation impossibility
claim.

## Provenance and limits

Krishnaswami's *ssa-v2*, `notes/concurrent/refinement.md` §4.15,
seventeenth pass, describes the chain argument and the revisions
in 2(f)–(h). He credits model assistance for the proof of his chain
statement and for identifying needed repairs. The five modules under
`lean/SSA/SC/Thread/` are `PoolLazyFwd`, `PoolLazyFwdStart`,
`PoolLazyS4`, `PoolLazyS4ChainLem` and `PoolLazyS4Chain`. The
[manifest][delta] covers all eight changed paths through the intervening
notes revisions. Silmaril supplied the adapter, comparisons and clients.

At these pins `PEOkKn` is an explicit premise. Entry and the move split
are proved. The step, individual move cases and `FwdRunOk` are
obligations. On 17 December 2026 Krishnaswami subsequently proved
[`peOkKn` at `2d0080c6`](krishnaswami-pe-proved.md). He composed it
with the chain proof and changed the base-move guard at `77bedd6d`,
then proved the continuation case at `4e6bef02`. See the
[chain and continuation theorems](krishnaswami-forward-guard.md)
for their separate imports. Full `Unif` does not follow from the
chain theorem alone.

## Reproduce

Run from the Silmaril root with Bash. The [version clients][clients]
also reject substituting the single-receipt theorem or the wrong move
obligation.

```bash
set -eu
m=Silmaril.SSA.KrishnaswamiForwardChain.Thms
t=tests/ssa/forward-chain
clients=(tests/ssa/lazy-back-start/Examples.lean
         tests/ssa/unif-forward/{Clients,History,Examples}.lean
         tests/ssa/forward-s4/{Clients,Labels}.lean "$t"/{Clients,Examples,Takes}.lean)
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" | sort -u | xargs)
earlier=Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLazyFwdStart.Thms
make check CHECK_TARGETS="+$m +$earlier +Silmaril.SSA.KrishnaswamiPEKnown.Thms $deps"
python3 -B "$t/check_source.py"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  tests/ssa/krishnaswami/ClosureAudit.lean 8 KrishnaswamiForwardChain
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  for f in "${clients[@]}"; do
    mkdir -p "$tmp/$(dirname "$f")"
    lake env lean -DautoImplicit=false -DwarningAsError=true -o "$tmp/${f%.lean}.olean" "$f"
  done
  lake env lean -DautoImplicit=false -DwarningAsError=true --run \
    tests/ssa/forward-s4/Replay.lean +KrishnaswamiForwardChain \
    tests.ssa.«forward-chain».{Clients,Examples,Takes} Silmaril.SSA.KrishnaswamiPEKnown.Thms
)
node tests/ssa/krishnaswami/check_docs.cjs
```

The [checker][checker] defaults to the source compiler fingerprints.
For direct comparison, supply a local Git store and Lean 4.34.0
projects built at `12a1dcfa25edb35efda91b7370db4d45d2fa11b1`,
`e0e5f17e43374716da33145316c1971267c7fd24` and
`c44d1a9d3a0624998e63e1219a4112ad1ee31bd5`, in that order.

```bash
for proj in "$SSA_CHAIN" "$SSA_SUPPORT" "$SSA_PHASE"; do
  (cd "$proj" && lake --no-cache build +SSA.SC.Thread.PoolLazyFwdStart +SSA.SC.Thread.PoolLazyS4Chain)
done
python3 -B tests/ssa/forward-chain/check_source.py "$SSA_SOURCE" \
  "$SSA_CHAIN" "$SSA_SUPPORT" "$SSA_PHASE"
```

The [audit][audit] checks 103, 104 and 105 public signatures, data
values and eliminators, and ten auxiliaries per edition. Two of those
are proof matchers in hidden implementation modules. It checks
ownership, proof references, and the isolated chain import. The
[shared exporter][exporter] compares structure eliminators to a
common recursor application in both kernels. The checker verifies
243 build inputs per edition and [regenerates][adapter] 18 modules
and three name tables. Add `--output NEW_DIRECTORY` to save them.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[s4]: krishnaswami-forward-s4.md#chains-and-stages
[pe]: krishnaswami-pe-known.md#what-the-replacement-requires
[statement]: ../../../Silmaril/SSA/KrishnaswamiForwardS4/Thread/PoolLazyS4/Shared/Defs.lean
[result]: ../../../Silmaril/SSA/KrishnaswamiForwardChain/Thread/PoolLazyS4Chain/Thms.lean
[lem]: ../../../Silmaril/SSA/KrishnaswamiForwardChain/Thread/PoolLazyS4ChainLem/Thms.lean
[relation]: ../../../Silmaril/SSA/KrishnaswamiForwardChain/Phase/PoolLazyFwd/Defs.lean
[compare]: ../../../Silmaril/SSA/KrishnaswamiForwardChain/Comparison/Thms.lean
[takes]: ../../../tests/ssa/forward-chain/Takes.lean
[clients]: ../../../tests/ssa/forward-chain/Clients.lean
[examples]: ../../../tests/ssa/forward-chain/Examples.lean
[delta]: delta-forward-chain.tsv
[first]: forward-chain-12a1dcfa-names.tsv
[second]: forward-chain-e0e5f17e-names.tsv
[third]: forward-chain-c44d1a9d-names.tsv
[checker]: ../../../tests/ssa/forward-chain/check_source.py
[adapter]: ../../../tests/ssa/forward-chain/chain.py
[audit]: ../../../tests/ssa/forward-chain/Audit.lean
[exporter]: ../../../tests/ssa/forward-s4/ForwardAudit.lean
