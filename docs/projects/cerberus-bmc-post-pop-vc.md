# Race-free reader: post-pop tracked VC installation

At [Cerberus `b3e11ea3`][pin], [`MemoryModelCommon.extract_executions`][loop] pushes a solver scope, checks and blocks executions inside it, then pops. At the [caller][vc], the race-free branch flattens `final_state.vcs @ final_state.mem_vcs` in that order, builds `not (and vcs)`, simplifies it and calls `assert_and_track` with a fresh `negated_vcs` constant. The later check operates on the restored base queue plus this tracked assertion, not on the queue containing the enumerator's blockers.

The standalone opt-in [observer patch](../../tools/cerberus-bmc/post-pop-vc-v1.patch) compares every pre-enumeration and post-pop assertion by in-context AST identity and slot. Immediately after the actual `assert_and_track`, before the VC `Solver.check`, it verifies the unchanged prefix and one new slot. It checks that the installed root is either the actual payload or an implication whose operands are the actual tracker and payload, and records which case occurred. It also retains the ordered VC inputs in the two source families, the constructed conjunction and negation, simplified payload and tracker. The observer issues no checks and does not alter the query or interpret the operands of a lifetime condition. With the observer disabled the original `assert_and_track` expression is unchanged. The enabled path allocates the fresh tracker before constructing or simplifying the payload, matching the pinned OCaml call’s right-to-left argument evaluation. It refuses a run without concurrent all-executions extraction.

## Observed writable-global reader

On the [existing fixture](../../tests/cerberus/fixtures/global-reader-branch.c), the two snapshots were identical at all **1,315** slots. The actual installed assertion was a **tracking implication** appended at zero-based slot **1,315**, yielding 1,316 assertions. The source-family inventory was **25 body VCs and 0 memory VCs**. The ordinary output reported one consistent execution returning 23, zero reported races, and `No errors found. :)` after checking VCs. A run with the observer disabled produced byte-identical DOT and the same stdout apart from elapsed time; an opt-in run with all-executions disabled rejected without emitting a sidecar.

## Portable checked slice

The diagnostic sidecar uses in-context AST IDs plus printed expressions. For the portable slice, the observer instead interns Boolean terms by their actual AST identity in a fixed first-occurrence traversal of the queues and VC roots. References are dense table indices, shared by every occurrence of a term within the slice. They are not global names and must not be compared to references in another receipt. The observer checks the actual conjunction and negation operands, tracker declaration, and installed implication before writing this wire. The checked [fixture](../../tests/cerberus/fixtures/global-reader-branch-post-pop-vc-slice-v1.sexp) is an unedited output of the pinned replay.

`PostPopVC.check` checks the full ordered restored prefix, the one appended implication at the claimed slot, its exact tracker and payload references, and the raw `not (and …)` over the ordered body-then-memory references. It treats the original assertions, VC operands and simplified payload as opaque Boolean leaves. `BmcPostPopVC` accepts the actual slice and rejects tracker and payload substitutions and slot mutations. Run `lake build --wfail +tests.cerberus.BmcPostPopVC`.

The checker trusts the observer’s link to actual Z3 objects, their Boolean sorts, and the provenance of the tracker from the fresh-constant call and the payload from `Expr.simplify`. It does not check freshness inside opaque terms or show that the simplified payload is equivalent to the raw negation. It does not recheck solver status, validate lifetime operands, or prove UNSAT or complete enumeration. The separate [enumeration receipt](cerberus-bmc-enumerator.md) provides no VC status evidence.

## Reproduce

Use the [pinned build recipe](cerberus-bmc-upstream-global-reader.md#reproduce), applying `post-pop-vc-v1.patch` in the detached upstream checkout before building. No other overlay is required. In particular the separate lifetime observer is not co-applied; both may edit the same upstream call site. With `checkout` set to the absolute checkout path, run from a fresh output directory:

```sh
export CERB_INSTALL_PREFIX="$checkout/_build/install/default"
export SILMARIL_BMC_POST_POP_VC_V1="$PWD/post-pop-vc.sexp"
"$CERB_INSTALL_PREFIX/bin/cerberus-bmc" --nolibc --bmc=true --bmc-mode=c \
  --bmc_seq=false --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=3 \
  --bmc_all_execs=true --bmc_output_model=true --bmc_debug=6 \
  --bmc-cat="$checkout/runtime/bmc/rc11.cat" /path/to/global-reader-branch.c
```

For the portable slice use `SILMARIL_BMC_POST_POP_VC_SLICE_V1="$PWD/slice.sexp"` instead of the diagnostic variable. This selects the typed wire without changing the solver calls or their order.

Observed SHA-256: patch `eb18484c652c933f82d4da7f18bb3fc4c496196400dc9ddf8e9fc83dcd03620d`; portable slice `fc6607aaf5d84ad4996675b98b574f379fa350c47854b197c15dc3c53796891e`; input `6da70ae0d28ff79352ab68a631ef4e9d7bf664b79e2af8dcd9f8f52c9b79ab1b`.

## Body VC 3: exhaustive constructor check

Set `SILMARIL_BMC_BODY_VC3_V1=1` **in addition** to the portable-slice variable to append a typed refinement to the same output. It observes body item **3** and restored queue entry **169**, not the lifetime list or later solver result. The observer checks the exact ordered `or (isSpecified x) (and (not (isSpecified x)) (isUnspecified x))` AST, including reuse of the first recognizer application under `not`. It compares the declarations to the actual recognizers of `LoadedInteger.mk_sort`, and the restored equality RHS to the actual specified constructor of that datatype with an integer field. The declaration identity, ordered arguments, and equality LHS are checked on the live ASTs. The three tests and left side refer to the same typed operand by AST identity, not by symbol name or field value. The reported field was 17, which is not assumed by the checker or theorem.

[`Body3.positive_of_check`](../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/PostPopVC/Body3/Thms.lean) proves that the checked VC is true in every `Loaded` valuation. The two recognizers are exhaustive on the shared operand, so the expression is `b || (!b && !b)`. The stronger `positive_of_vc` uses only the body-item check, **not** the restored equality. A mutation changing only the equality scrutinee rejects the join with the constructor and field unchanged, while the body-item check still succeeds. This tests provenance, not a counterexample to VC 3's validity. The result interprets the observed body item after individual VC simplification; it does not explain its source occurrence, validate individual or aggregate simplification, or prove UNSAT.

Two pinned runs reproduced the full wire byte for byte (SHA-256 `78e2c2c827431d90495d2a15c03f050be06ad94d5eb2afcdcf1a2bc13f97a0df`). The prefix matched the existing portable fixture byte for byte, so the regression stores only the appended [refinement](../../tests/cerberus/fixtures/global-reader-branch-body-vc3-v1.sexp) (SHA-256 `52a778c95cc669dc5d5bfc84aa47bce663c03d12a78cb5882a787f7d68b9425c`). Check with `lake build --wfail +tests.cerberus.BmcBodyVC3`.

## Body VC 1: validity from an installed premise

Set `SILMARIL_BMC_BODY_VC1_V1=1` with the portable-slice variable (instead of the VC 3 flag) to append the body item **1** / restored slot **172** refinement. In projection order, the actual VC is `and (not (isNull p)) (not (getProv p ≤ 0))`. The observer checks the actual ordered operators, the null recognizer and integer provenance accessor of the live PNVI datatype, and equality of their pointer arguments to the LHS at slot 172. The RHS must use the allocated-pointer constructor of that same datatype; the observer verifies its actual integer provenance field and its address sort. In this run that field was **1**. The checker compares the captured field and bound, rather than assuming those values or using printed names.

[`Body1.positive_of_binding`](../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/PostPopVC/Body1/Thms.lean) interprets the three PNVI constructors, null recognition and the allocated provenance projection. Addresses are opaque, and the provenance accessor outside the allocated constructor is left arbitrary. If the restored equality holds in the same valuation, the positive item holds. [`countermodel_without_binding`](../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/PostPopVC/Body1/Thms.lean) keeps the allocated tag and address but puts the provenance at the comparison bound, making the VC false and violating the equality. This is a typed countermodel to the **isolated** item, not to the rest of the queue. No source occurrence, load/kill lifetime condition, simplification equivalence or solver result is inferred.

Two actual runs reproduced the joined wire (SHA-256 `80dc8e5341c089c7f7a12466770be00e7e02232c41cacc0dff64c6deeebac1c7`). The unchanged queue prefix fixture and the [appended refinement](../../tests/cerberus/fixtures/global-reader-branch-body-vc1-v1.sexp) (SHA-256 `fe70a223046365727ec90eeb7ba68191f09796e1759b15edfa415cd93a3aa295`) are checked together by `lake build --wfail +tests.cerberus.BmcBodyVC1`. The controls reject altered equality/selector operands and a field that fails to exceed the bound.

[pin]: https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a
[loop]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L1150-L1203
[vc]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc.ml#L410-L457
