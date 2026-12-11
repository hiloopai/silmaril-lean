# A typed realization for the installed PNVI comparisons

This is a conditional model interpretation of the [slot 1315 bounds
slice](cerberus-bmc-slot-bounds.md), not a proof of slot 1315 from native
models. No query, capture, proof rule, or installed input changes.

`Bounds.Realization.Decl` fixes the actual five pointer names, the named
allocation UFs, the address/index and provenance selectors, and the
constructors with their arities and domain/range sorts. The tester symbol
is a representation of the checked `(is Ptr_PNVI 1)` role, not a claim
about native tester spelling. `linkSite` joins the already checked bounds
syntax to the exact pointer name in this sub-signature. The live tool also
checks the five expected site ordinals; a different registered constant is
not interchangeable at a pinned site. Lower `ge index min` becomes standard
`min ≤ index`; the upper comparison remains `max ≤ index` at the leaf.

Given **one** `Uflia.Model` of this signature, `Datatype` requires the
constructor-domain presentations (`Ptr_PNVI` as allocated/null/function;
`Addr_PNVI` as one integer field). It requires that the actual typed
constructor operations agree with those presentations, that selectors work
on their matching constructors, and that the actual tester is the null
tester. Plain UFLIA user sorts do not themselves imply these facts. The
projected provenance and address on nonmatching constructors are the values
of those same total operations in that model, after inverse transport. Both
allocation functions are read from that same model and remain distinct;
there are no independent truth fields for any comparison.

`Realization.ingredients` gives agreement on the two selector paths and the
null test. `Realization.checked_ref` proves that the term at a linked
comparison ref evaluated in `Bounds.realize` agrees with the corresponding
fixed `Uflia.Model.eval` term under `Datatype`. It proves an equivalence,
not the truth of either side. The earlier installed evaluator decomposition
is still a theorem specifically about `Bounds.realize`. The **32/32** scratch
inventory refers only to Boolean leaf projection of the wrapper under a
stipulated realization, not to a fully reflected asserted proof leaf.

## Smallest remaining actual-query transfer

Start at **7513**, not the whole wrapper or an earlier SAT witness. For one
interpretation of the **actual later typed query**, restrict that same
interpretation to the two PNVI carriers and the exact live declarations in
this fragment. For 7513 its exercised declarations are the constant at 631,
`get_addr` at 1338, `get_index_pnvi` at 1356, `get_prov` at 7509 and
`__alloc_min!1` at 7512. The restriction must preserve those operation
applications (including off-constructor behavior) and satisfy `Datatype`;
then show the original ref's normalized `ge` is evaluated by the standard
integer order used in the restricted typed term. This is an identity and
model-restriction obligation, not an assumption that 7513 has a particular
truth value. The observer's exact wire gives shape and the expected roles
but does not supply this semantic restriction. A completed evaluator
transfer for 7513 would still say nothing about satisfaction of the other
wrapper leaves or the preceding 1,315 assertions, and would not activate the
tracker or establish UNSAT.

## Checks

On the unchanged split pinned DAG/asserted section run
`python3 tools/cerberus-bmc/test-bounds-realization.py PATH_TO_SPLIT_PACKET`.
This checks the ten linked comparisons and rejects both a replacement by an
unregistered same-sort pointer and a replacement by a different registered
same-sort pointer. The tool also checks a small coherent typed model with
nonmatching selectors and distinct min/max values. That example checks the
conditional semantics only; it is not a model of the pinned query.
