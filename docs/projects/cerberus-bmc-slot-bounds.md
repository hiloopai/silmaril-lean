# Cerberus BMC: the PNVI allocation comparisons in slot 1315

Run `python3 tools/cerberus-bmc/test-slot-bounds.py PATH_TO_SPLIT_PACKET`
on the unmodified pinned `read_g` DAG and asserted section; see
[accessor replay](cerberus-bmc-accessor-replay.md) for the capture and splitter.
The optional native accessor cut is not needed for these terms. This check
adds no native overlay, query, assertion, or proof rule.

## Structural attribution

`Bounds.checkSlot` checks the final ordered installed row (slot 1315, ref
7572), its 1,315 preceding rows and the exact separate effective tracker
(ref 7506). It checks the shape `tracker → ¬ and(children)`; it does not
assume the tracker is true. The payload of the pinned row has 21 children.

`Bounds.checkPair` requires both ordered comparison roots to occur inside
that actual implication payload, the exact `Ptr_PNVI` and `Addr_PNVI`
datatype schemas, the ordered accessor roles and signatures, and the exact
distinct unary Int-to-Int UF declarations `__alloc_min!1` and `__alloc_max!2`.
It follows actual packet references on both chains; no equality of projected
values is used to justify wiring. Ref **7513** is specifically
`get_index_pnvi(get_addr(631)) ≥ __alloc_min!1(get_prov(631))`: refs 1356,
1338, 7512, and 7509, respectively. The upper comparison ref 7515 is
`__alloc_max!2(get_prov(631)) ≤ get_index_pnvi(get_addr(631))` and shares the
same index and provenance refs. In particular 7515 is **not** encoded as
`index ≤ allocMax`: negation in its surrounding clause is outside the leaf.
The four other accepted pairs are 7524/7526, 7537/7539, 7552/7554 and
7565/7567. All five pairs check their own wiring rather than inheriting it by
pattern analogy.

## Evaluator agreement and its limits

`Bounds.comparison_agrees` and `comparison_bit` use the same `Replay.eval` /
`Replay.Boolean.bits` interpretation that feeds `TypedOr.Packet.eval`.
`Bounds.installed_agrees` decomposes that evaluator, in the same realization,
into the earlier queue rows, the *separate* effective tracker bit, and the
negated payload conjunction. The ten comparisons are not new queue rows.

Reusing `Body1.Pointer`, provenance uses its existing total selector. An
allocated pointer projects its address (the integer index representation
already used in `PointerSupport.Semantics`); `Addr_PNVI` has just the checked
one-constructor integer field. For a nonmatching constructor a single shared
off-address function supplies its address; no allocation assumption is made.
The exact allocation symbols have no existing Cerberus Lean interpretation
to reuse here. `Bounds.PNVI` therefore takes two shared, total unary integer
functions, without imposing relations on them or identifying them with
other allocation functions. Null and function controls exercise shared
off-constructor provenance and address; an allocated control verifies that
those off-fields are not used on the matching constructor.

This gives evaluator agreement **for any supplied shared projection**. To
transfer it to an arbitrary actual solver model still requires a realization
that agrees on the typed pointer constants, total selectors, the two UFs,
other payload leaves, and the original queue. The projection does not prove
that such a realization has been obtained from an actual solver model.
The earlier null/provenance/loaded scratch projection can use the same pointer
and off-provenance functions; the composed scratch inventory recognizes all
32 Boolean leaves of the wrapper. That inventory is not full model adequacy
or a new checked asserted proof leaf. The native observer remains the
attribution boundary. No false-root replay or UNSAT claim is made.

The pinned controls reject swapped lower/upper UF roles and wrong same-sort
pointer references on either selector chain.
