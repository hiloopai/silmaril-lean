# From actual Common RF assertions to scalar read facts

This is the semantic follow-up to the [exact RF capture](cerberus-bmc-exact-rf.md). `ExactRf.Semantics.Valuation` extends the existing write valuation, which already contains the PNVI and guard interpretation. It adds `rf_inv`, event type, event guard and wrapped `rval`. `rf_inv` takes values in the six-event `Fin` carrier of the checked datatype inventory. In particular it is not a source-selection witness constructed after checking a graph.

`Holds` evaluates the actual queued guard, type, `rval`, and RF references. `evalMatched` proves that the DAG interpreter and matched tree interpreter agree, reading the constructor targeted by each actual tester parameter. `attach` additionally checks the inlined event and read-operand names against the actual trees using the same RF template. The type and guard functions are initially unconstrained, and the read definitions equate the wrapped reads to the actual primitive loaded names in the shared guard valuation.

`Attributed.reads` proves that each admitted read chooses an active Store. The `RMW` disjunct cannot be true for this inventory under the attached type definitions. The ordered `same_loc` bit is obtained from the RF implication itself. Zero offset uses the actual Common base equation to equate the read pointer's index to the read base, then uses the established active PNVI footprints for both events; it does **not** follow merely from the `same_loc` bit. The needed premises are the existing pointer `Holds` (support plus span equations), write `Holds`, signed setup `Holds`, and satisfaction of the attached RF/Common assertions. It does not need an additional address identity, allocation premise, or an assumption that the source is non-initial.

From the linked write assertions the chosen ordinary store has a specified wrapped integer payload. The indexed-value expression returns it unchanged, and the selected RF arm equates the wrapped read to it. For the initial store both unspecified tests succeed and the actual specified/get-Int/range branch instead forces a specified signed in-range read, not equality with the unspecified payload. The signed endpoints follow from the installed setup equations.

The checked AST retains both arms of every `ite`. For the admitted fragment the interpreter uses typed constructor testers and selectors. Wrong-constructor selectors have arbitrary fixed results; array selection uses the chosen interpretation of the specified array, or the fixed wrong-selector array for an unspecified one. The proof works for any such assignments: the base integer arms are selected and the inactive alternatives impose no equations on fallback values. This is not a transport theorem for arbitrary Z3 valuations.

## Scalar specialization in both directions

The RF roots for reads `2` and `5` are at zero-based Common positions
`180,181` and `mem_bindings` positions `182,183`. The recorded pre-block
memory insertion starts at absolute slot `176`, so the roots are installed
at `358,359`. The observer checks actual queue identity; the portable
`ExactRf` link and semantic attachment match the **whole typed trees** of
these two roots, including the unselected branches, not the entire queue
or the provenance of an arbitrary received wire.

`Attributed.scalarReadCheck_iff` relates one such root's evaluation to
`BaseWitness.Witness.checkRead` for either read and any source in the
six-Event carrier. `ScalarReadSpecializes` aligns the two selectors and the
read role, guards, source type, and directional location bit. It relates the
read's wrapped integer operand to the local specified and signed-range bits;
for store candidates it relates the scalar write operand to the local
unspecified and indexed-equality bits. None of these premises asserts either
root's outcome. The proof evaluates the typed tree's context and scalar
value branch. Nonstores cannot satisfy the type conjunct, regardless of
what their write accessor returns. The base scalar arm ignores the index;
zero offset/ordinary pointer compatibility are separate footprint facts from
the pointer-support check, not consequences of this equivalence.

A fixture test discharges those operand premises for an independent finite
scalar table on the true-arm sample and compares both exact captured roots
against the corresponding local bits for **all six sources**. It admits the
matching specified store and the unspecified Create fallback for both roots,
and rejects wrong specified payloads, inactive stores, and read sources.
The existing `BmcExactRf` syntax controls also reject reversed offset operands
and swapped `same_loc` endpoints in the captured trees. This is base RF
admissibility only: the existing CAT controls separately
reject the initial-source execution. The sampled test valuations are not
claims about a second upstream solver model.

### Instantiation on one admitted run

A separate `BmcOperationalComparison` regression instantiates the theorem
at the two **actually selected** sources: read `2` selects store `1`, and
read `5` selects store `3`. `checkSample` checks the projected executions
against the enumerator's iterations in paired order; the test takes the
execution and enumerator iteration at index `0`. `Admission.check` uses that
very execution and iteration. It checks function/iteration keys and linked
queue slots, and validates the graph readouts against the certified table.
Both proofs use `table.valuation.rf` from that single successful check;
neither reassigns selectors or substitutes the independent scalar table.
These joins check consistency of the supplied receipts, not their authenticity.

- **Derived:** the admitted CAT result gives the two installed inverse
  selectors. Linked RF semantics supplies guards, types, the ordered location
  facts and wrapped read operands; linked active-write clauses supply the
  wrapped store operands. The local rank selectors are derived from the
  canonical passing witness and its lift.
- **Checked by index on this fixture:** for each of the six installed Events,
  the chosen finite embedding must be the inverse of the checked occurrence
  map. In particular the initializer, the inactive store and both reads
  are included. The test rejects the embedding that swaps reads `2` and `5`.
  It then checks the four selected read/writer endpoints against the local
  guard/result and source ranks, and compares the reindexed local role,
  activity, directional location, specified, range and value bits with the
  corresponding facts from the same admitted interpretation.
- **Supplied:** the receipts, typed prepared chain, and checked local
  model-side span/setup input. The fixture proposes the cardinality cast as
  its embedding and checks it rather than assuming numeric ID equality.
  None of these inputs supplies a replacement scalar table or an equality of
  root evaluations.

The first structural projection theorem still missing is a typed Event-to-
vertex equivalence derived from `Receipt.Static`'s rooted occurrence map and
the admitted Event inventory, with equations identifying the two read paths
and their writer paths with the corresponding local ranks up to that map.
It would remove the fixture's candidate cast and endpoint checks. A separate
operand projection must then transport the admitted read/write and footprint
facts along that equivalence to the specialized metadata. The present
instantiation covers only the two actual selections, not hypothetical
selectors in the admitted valuation.

`BmcExactRfSemantics` also exercises both branch outcomes, alternate unused selector values, and positive isolated initial-source cases. In particular `guard=18` with `rf_inv(guard)=initial` and the no arm producing `31` satisfies the local RF/guard/pointer/write/setup slice; this is not a CAT-accepted execution. Controls reject inactive and read sources, mismatched specified reads, unspecified or out-of-range reads from the initial source, wrong ordered location, and corrupted guard/type/rval interpretations. A shifted source base still passes the isolated scalar RF formula but fails the actual pointer/base assertions. The [queued CAT trace](cerberus-bmc-cat-source.md) captures the clauses used in the next source-elimination proof. Extraction from a single revalidated enumeration model remains separate.
