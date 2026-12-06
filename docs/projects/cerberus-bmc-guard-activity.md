# Conditional agreement of all six captured row guards

`Activity.agrees` proves that interpreting each of the six actual [generator-stage row guards](cerberus-bmc-upstream-skeleton.md) gives the corresponding `Branch.Shape.fixed` activity bit. `Activity.typedCarrier` enumerates the full typed carrier; the [skeleton certificate](cerberus-bmc-skeleton-correspondence.md) gives the ID bijection to the upstream carrier. Row identity is obtained by typed ID and certified provenance, not position or guard shape. In particular both negative-polarity store rows remain in the result, including the inactive store.

## Exact recognition and interpretation

`Activity.Matches` checks the original Boolean trees, including grouping and empty `or`, at all six mapped IDs. It does not compare simplified formulas, look at a model, or use rendered edges. Failure to find or evaluate a row is `none`, not `false`. The optional guard path in `CheckSkeletonCorrespondence` now checks both the decision profile and this activity profile on the supplied artifacts.

The [decision theorem](cerberus-bmc-guard-decision.md) uses the exact queued `BindLet` slice, the target bounds, and the primitive specified in-range signed read. The remaining factors can be discharged directly by interpreting the captured guard trees, **without any additional queued clause or continuation premise**:

| Row | Captured factors and their evaluation |
| --- | --- |
| Synthesized initial store | Literal `true`. |
| Prefix store | Two negated literal drop flags and the `true` store guard. |
| Guard load | One negated literal drop flag and the `true` load guard. |
| Yes / no store | Shared negated prefix and case drop terms, plus a true tail factor. The case drop is false: the specified path has a false leaf, and the unspecified path has an `End` choice disjunction with a false leaf in each alternative. The two retained bits are the linked decision and its negation. |
| Result load | The negated drop term covers the prefix, the case, and both arms. Both branch-selected arm drops are false by their leaves. The remaining load factor is true. No value for the result read is necessary. |

In pinned `backend/bmc/bmc_incremental.ml`, `BmcConcActions.do_create` / `intermediate_to_bmc_actions` (4643–4778) emit the synthesized initial write and the ordinary load/store leaf guards. `guard_action` (4527) prepends a conjunct; `do_actions_e` (4858–4934) uses case/if guards and the negated left-hand drop-continuation to guard sequence suffixes. `BmcDropCont.drop_cont_e` (1994–2058) supplies the false action/pure leaves and combines them under `Ecase`, `End`, `Eif`, and sequence rules. The theorem checks the resulting captured terms, not a general correspondence for those generation rules.

## Boundary and tests

No extra initialization or memory premise is needed **for the guards**: the initial row is marked active independently of its payload. The primitive read's specified value and admitted range remain explicit. In the pinned upstream solver those values depend on memory-model obligations; e.g. `backend/bmc/bmc_conc.ml:895–946` constrains an active read to equal its indexed specified write, or constrains a read from unspecified data to be specified and in range. This theorem does not import those assertions, prove which write is read, or equate initial memory or addresses. External target bounds are still those described by the decision theorem.

This is a theorem about the v1 Lean evaluator and its valuations, not a verified translation of arbitrary Z3 models or the entire VC. Tests use independently constructed valuations satisfying the entire queued slice. In typed row order, `17` yields `[true,true,true,true,false,true]` and `18` yields `[true,true,true,false,true,true]`; the latter also reverses the input row and ordinary partition lists. Conjoining `true` with any one of the six captured guards is rejected despite preserving its value. The profile does not infer anything about omitted candidates, addresses/data dependencies, general bounds/unrolling, or same-model extraction.

```sh
lake build --no-cache --wfail +tests.cerberus.BmcGuardDecision
```
