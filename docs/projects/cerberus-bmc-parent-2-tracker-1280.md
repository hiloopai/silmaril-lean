# The tracker dependency at native node 1280

The pinned native proof attributes false root 0 to parents `[1,2,1281]`.
The immediate dependencies of parent 2 are `[3,1271,1280]`. This cut picks
**1280**: the asserted activation, not the installed implication and not an
input of parent 1281. The native observer remains the attribution boundary
for the parent edge. Lean checks the emitted leaf in the existing scoped
certificate, not the inference at parent 2. In particular, the 55-leaf
root inventory is still diagnostic.

Use the same split v4 packet as [the tracked attachment](cerberus-bmc-tracked-attachment.md).
Run `python3 tools/cerberus-bmc/test-concrete-tracker-1280.py PATH_TO_SPLIT_PACKET`.
`Parent2.check` requires accepted node 1280 at ref 7506 with empty context,
computed support exactly `[tracker]`, and the exact term for the typed
Boolean declaration. Parent 1281 still computes slots 172 and 173 only.
The controls remove the tracker row (which is not necessary for 1281) or
substitute the wrapper for activation (rejected by the scoped importer).

## One concrete compatible PNVI interpretation

`Concrete.model` uses `Body1.Pointer Int` and `Int` for `Ptr_PNVI` and
`Addr_PNVI`, respectively. It interprets the exact allocated constructor key
and profile as `Pointer.allocated` on its ordered integer/address arguments.
The same packet-indexed assignment supplies all other heads; equal keys
with the same profiles do not get independent values. `Parent2.coherent`
constructs the already-defined allocated projection law for this model
without a coherence hypothesis, and `tracker_value` shows that choosing
this constructor does not change the supplied tracker assignment.

`Parent2.tracker_holds` transports effective activation in `Tracked.Holds`
to the exact replay term at ref 7506. `Parent2.both` interprets node 1280 and
the non-null conclusion at 1281 in **one** replay assignment restricted
from the concrete ambient model. It still assumes `Tracked.Holds` for that
model and the shared residual interpretation; it does not derive those
assignments from a native later-query model or prove the remaining datatype
operations coherent. In particular, it does not relate the proof-only null
constructor to a new installed ambient head.

Nodes 3 and 1271 remain open. The latter's pinned native premises involve
`specified_Int`/`unspecified_Int` tests on the same loaded operand, not the
allocation bounds. Their replay needs a constructor coverage law, shared
Boolean interpretation and exact scoped discharge. Do not replace this by
Boolean values chosen separately for the two recognizer occurrences.

No false-root proof, native-model agreement, or UNSAT claim follows.
