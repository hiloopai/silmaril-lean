# Checked typed elaboration of the installed ref 7513

This cut starts at the live typed DAG of the pinned later `read_g` query. No
query, observer, packet shape, proof rule, or solver invocation changes. Run
`python3 tools/cerberus-bmc/test-lower-7513.py PATH_TO_SPLIT_PACKET` on the
unchanged v4 DAG and asserted section.

## Where the later-query evaluator stops

`TypedOr.Packet.eval` evaluates rows with a supplied Boolean term
interpretation. `Replay.eval` gives some interpreted cases but falls back to
`Model.atom`; those bits do not constitute a coherent typed interpretation
of the entire live query. There is no checked adapter here from this packet
into a full later-query typed evaluator. In particular the packet includes
`select` over an array at ref 1039 (reachable from earlier slot 358/ref 1092).
The fixed-sort `Uflia` core used below does not interpret arrays, and the
packet declaration signatures do not by themselves enforce datatype laws.
The earlier `Bounds.realize` and the 32/32 Boolean leaf inventory also do
not supply the missing adapter.

## Minimal transfer that is checked

`Lower.check` verifies ref 7513 as the third ordered child of the conjunction
inside actual slot 1315/ref 7572. It reuses the checked wrapper and the
existing exact lower-shape link, requiring the actual pointer name/site and
both selector paths from ref 631. Ref 7513's native comparison is
`ge(index(address(pointer)), min(provenance(pointer)))`. Normalization uses
the interpreted `le` with **bound first**, not an uninterpreted Boolean or a
commutative operand match.

`Lower.ambient p` is a wider, packet-indexed signature of named application
heads at Bool, Int and datatype sorts. Head membership requires a checked
occurrence with the same key and ordered input and output sorts. A symbol
is the key at that profile, not the reference to an occurrence, so both
paths read the same pointer symbol. The elaboration chooses exactly the
five checked heads used by 7513. It constructs neither a typed problem for
the queue nor a satisfying model of it.

For **every** typed `Uflia.Model` of this ambient signature, `eval_reduct`
proves that evaluating the elaboration preserves evaluation under the
five-head reduct, using the existing `Uflia.Model.eval_map`. The reduct
keeps carriers and reads the very same model operations. `holds_order`
independently spells out those five reads and the standard integer order.
`pnvi_term` checks that the same normalized formula maps to the previous
pinned PNVI typed term at site 0. These are unconditional equalities of
evaluation/term construction in the stated typed scope, not model premises
that assert the desired comparison result.

The missing semantic transfer is from an interpretation of the **actual
later query** to this packet-indexed typed interpretation, preserving the
same operation denotations/total-selector behavior and datatype coherence.
No earlier assertion, separate tracker truth, truth of ref 7513, full
adequacy of slot 1315, false root, or UNSAT is concluded here.

The live controls reject reversing comparison operands, swapping the exact
min head for max, moving the same reference to a different payload child,
and changing the pointer on the index path.
