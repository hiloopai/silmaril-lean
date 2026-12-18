# Framing a chain of takes and stating the stage invariant

[Neel Krishnaswami][notice] proves that a chain of takes using part
of an observer's resource can run with the rest of that resource
left in place. At `cf4d4394` he also gives a candidate invariant
for the forward simulation of a stage of the loop and proves
`S4KeepOk → FwdRunOk`. Establishing and preserving that invariant
are the obligations in `S4KeepOk`.

For Krishnaswami’s next forward proofs and two independent checks of
the historical premises, see [the environment cases at f0941925](krishnaswami-fwd-env-rest.md).

Silmaril's independent [framed probe theorem][comparison] combines
the frame lemma with Krishnaswami's [known-name chain theorem][guard].
It lets a caller use the pool-side information at the end of the
given dark run, before choosing the chain.

```lean
module
import Silmaril.SSA.KrishnaswamiStageInvariant.Thms

open SSA.Vcf4d4394.SC.Pool

#check Move.take_frame
#check RawChain.frame
#check Comparison.takesPool_iff
#check Comparison.framedProbe
#check FwdHyp.round
#check S4KeepOk
#check fwdRunOk_of
```

## What survives a chain?

Write `Join g f gf` when the observer's whole resource `gf`
is the composition of `g` with frame `f`. Assume the pool fits
with `gf`. The [frame lemmas][frame] do not require the pool to fit
with `g`.

| Input from the smaller part | Output from the whole |
| --- | --- |
| An acquisition, destruction, join or result collection | The same move and target pool, with the same frame attached to the resulting part and a proof of fit |
| A `RawChain` of acquisitions, destructions and joins | A `TakeChain` with the same endpoint pools, fit after every move, updated lock and thread sides, and the frame still attached |

A result may be collected at the last probe. It cannot be an
intermediate link. The [cell client][cell] lifts a genuine
collection on the standard heap and retains the singleton cell at
address 9 with value 7. The [nonempty chain client][join] extends
the observer handle by a fresh cell, joins a stopped thread and
retrieves its payload with that cell still present. The endpoint
pools are provably different.

Taking a free lock makes it held or removes it. Joining a stopped
thread removes it. Consequently any free lock or stopped thread
*still available* at the end was there throughout, with unchanged
membership in the corresponding pool-side set. This proves
`Comparison.takesPool_iff` for a move that is possible at the
end. It does not assert that the entire side sets are unchanged.

For `Comparison.framedProbe`, fit at the end of the dark run follows
from initial fit and reachability. Frame the chain, use the equivalence
for the last probe, frame that move, then apply `givenChainOk`.
Refinement, the start and stop conditions, support, initial knowledge
of the name, and the given dark run remain premises.
The [terminal join client][probe] checks that the resource received
omits the name.

## What does the stage have to remember?

The [invariant header][defs] uses a list of rounds already begun.
An `OLRd` records one round's renaming, stand-ins, ghost, states
and lock and thread sides. `OpaqueRd` splits the other threads
into the real rest and the pool assigned to the round environment.
`S4At` relates the ordered list to the current stage.

| Clause | Information retained |
| --- | --- |
| `rounds`, `colours`, `head`, `later` | Round history, thread families, first reading and later threads in each real rest |
| `i1` | An opaque reading of each round with a forward relation, lazy reachability and no outstanding liberal stand-in |
| `i2`, `i2k`, `i3` | Support excluding a name and a dark run for that name, in the applicable round's own renaming |
| `i4`, `i4k` | Exclusion of tokens after raw chains from the product of slots other than table entries |
| `i5`, `i5t` | A witnessing round whose side includes the pertinent lock or thread entry |

`NotGiven` in clauses I2–I3 supplies support and a dark run.
The [opaque reading client][opaque] also assumes initial knowledge
of the name, refinement, stop, start and fit. Its terminal probe
uses a part that composes with a frame to give the actual observer
part. There is no assertion that the I4 product always admits that
decomposition.

`NoExp` in I4 tests lock copies only when they are free in the
own table. Both tests exclude names in `x.priv`. Every remaining
own thread entry is tested. The predicate quantifies over
every product and raw chain, including the empty chain. The
[token client][clients] shows how a single token in such a product
would violate the thread clause. It makes no reachability claim.

## Why is the run theorem conditional?

[Krishnaswami's two proofs][thms] serve different purposes.
`FwdHyp.round` transfers the model hypotheses to the round
environment at the same name set, with marking `roundF` and
result relation `resLeast`. `fwdRunOk_of` chooses the simulation
relation `FwdAt ∧ S4Inv`. Its argument `S4KeepOk` owes the
invariant at every admitted start, the copy and disclosure tests,
and preservation for **every** matching target satisfying the
stated renaming and transition conditions.

The resulting `FwdRunOk` still assumes the model and equivariance
hypotheses, the chain property, step and move simulations at all
the specified environments, `UnifHypR` and the loop-body refinement
premise. The free-copy observer and the [real product in `FwdAt`][product] matter here. The [client][clients] rejects an application
at the earlier continuation edition's run type.

Krishnaswami's `notes/concurrent/refinement.md` §4.15, eighteenth
pass, points 7–9, flags questions about the initial history, token
exclusion, the opaque reading and the interpretation of I5. At this
pin, the library has no proof of `S4KeepOk` or of full `Unif`.

## Provenance and checks

The [manifest][delta] covers the five changed paths from
`30ccd958` through `5dec2032` to
`cf4d43945702a529c117269f94400e52b738a116`. The two new modules
are `lean/SSA/SC/Thread/PoolLazyS4Frame.lean` and
`lean/SSA/SC/Thread/PoolLazyS4Inv.lean`. Krishnaswami credits
model assistance with the proof of his frame statement. The
[comparison][comparison], clients and adapter are Silmaril's.

The [owner table][names] covers 69 source declarations. The
[audit][audit] accounts for all 81 compiler records in the two
modules, including a private proof helper and 11 generated
auxiliaries. It also checks eight earlier label and slot helpers,
24 inputs of the revised observer and heap relation, and the
owners and hidden proof references for both independent theorems.
The dependency names must agree with the free-copy, round-step and
product editions in their original order.
The audit checks that the run proof calls the revised entry theorem.

Three generated size declarations for `OLRd` differ between
compilers. Lean 4.34.0 includes an extra instance binder for the
size of membership proofs in `sem q`. The [comparison of sizes][size]
requires the exact binder type and its position. The only permitted
use is forwarding the instance in the same position to either of
the two size helpers. All remaining types and data values must
match. Both complete compiler exports have separate fingerprints.

### Check the release from the Silmaril root

Use the [check script][checks] to build the headers, run the clients,
verify documentation, audit axiom dependencies and replay both import orders.

```bash
bash tests/ssa/stage-invariant/check.sh
```

The [checker][checker] compares both import orders against a
fingerprint by default. For direct comparison, set `SSA_SOURCE`
to a local Git store and `SSA_STAGE` to the original Lean 4.34.0
project at the pin. This checks the parent chain, digests and 241
build inputs, [regenerates][adapter] six split modules and the table
and compares the compiler exports. The `--lean-only` option limits
the direct source check to Lean and build inputs. It does not read the
two original Markdown files in the manifest.

```bash
(cd "$SSA_STAGE" && lake --no-cache build +SSA.SC.Thread.PoolLazyS4Inv)
python3 -B tests/ssa/stage-invariant/check_source.py --lean-only "$SSA_SOURCE" "$SSA_STAGE"
```

[join]: ../../../tests/ssa/stage-invariant/Join.lean
[checker]: ../../../tests/ssa/stage-invariant/check_source.py
[adapter]: ../../../tests/ssa/stage-invariant/stage.py
[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[comparison]: ../../../Silmaril/SSA/KrishnaswamiStageInvariant/Comparison/Thms.lean
[guard]: krishnaswami-forward-guard.md
[frame]: ../../../Silmaril/SSA/KrishnaswamiStageInvariant/Thread/PoolLazyS4Frame/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiStageInvariant/Thread/PoolLazyS4Inv/Defs.lean
[thms]: ../../../Silmaril/SSA/KrishnaswamiStageInvariant/Thread/PoolLazyS4Inv/Thms.lean
[clients]: ../../../tests/ssa/stage-invariant/Clients.lean
[cell]: ../../../tests/ssa/stage-invariant/Cell.lean
[probe]: ../../../tests/ssa/stage-invariant/Probe.lean
[opaque]: ../../../tests/ssa/stage-invariant/Opaque.lean
[audit]: ../../../tests/ssa/stage-invariant/Audit.lean
[size]: ../../../tests/ssa/stage-invariant/size_of.py
[delta]: delta-stage-invariant.tsv
[names]: stage-invariant-names.tsv
[product]: krishnaswami-forward-heap.md
[checks]: ../../../tests/ssa/stage-invariant/check.sh
